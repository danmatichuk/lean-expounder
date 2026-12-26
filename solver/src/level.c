/* Universe levels, hash-consed, with the complete decision procedure for <= (level.sml). */
#include "mlc.h"
#include "mode.h"

Level *lv_zero;
LevelList *ll_empty;
static Level **ltab = NULL; static uint32_t lcap = 0, lused = 0;
static int lcounter = 0;
static IMap eqCache;

static uint32_t lhash(int kind, Level *a, Level *b, int p) {
  uint64_t h = (uint64_t)kind * 0x9E3779B97F4A7C15ULL;
  h = mix64(h ^ (uint64_t)(a ? a->id + 1 : 0));
  h = mix64(h ^ ((uint64_t)(b ? b->id + 1 : 0) << 1));
  h = mix64(h ^ (uint64_t)(uint32_t)p);
  return (uint32_t)h;
}
static uint32_t lhashL(Level *l) { return lhash(l->kind, l->a, l->b, l->p); }

/* A level is a graph with shared parts: a height that uses each earlier one twice, as those of function types do, has few nodes, but
   written out it doubles with each step. What is asked of every level is found out when it is made (fl); what walks through a level goes
   through each part of a big one once: with a table of results, or with seenAt. size: the nodes of the level written out, up to LV_HUGE. */
enum { LF_ZERO = 1, LF_NZ = 2, LF_SPLIT = 4, LF_OPEN = 8, LF_MONONZ = 16 };
#define LV_BIG 256
#define LV_HUGE 1000000000u
static void lv_facts(Level *l) {
  Level *a = l->a, *b = l->b; uint8_t f = 0; uint64_t n = 1 + (a ? (uint64_t)a->size : 0) + (b ? (uint64_t)b->size : 0);
  l->size = n > LV_HUGE ? LV_HUGE : (uint32_t)n;
  switch (l->kind) {
    case L_ZERO: f = LF_ZERO; break;
    case L_SUCC: f = LF_NZ | LF_MONONZ | (a->fl & (LF_SPLIT | LF_OPEN)); break;
    case L_MAX: f = (a->fl & b->fl & LF_ZERO) | ((a->fl | b->fl) & (LF_NZ | LF_MONONZ | LF_SPLIT | LF_OPEN)); break;
    case L_IMAX: f = (b->fl & (LF_ZERO | LF_NZ | LF_MONONZ)) | ((a->fl | b->fl) & (LF_SPLIT | LF_OPEN)); if (!(b->fl & (LF_ZERO | LF_NZ))) f |= LF_SPLIT; break;
    case L_DUAL: f = (a->fl & LF_ZERO) | (l->hp ? LF_OPEN : 0); break;
    default: { char c = name_str(l->p)[0]; if (c == '?' || c == '$') f = LF_OPEN; else f = LF_MONONZ; }
  }
  l->fl = f;
}
/* one walk (newWalk) through big levels: was this part met, with a value v at least as great? If not, now it is */
static IMap seenLv; static uint64_t seenWalk = 0;
static void newWalk(void) { if (!seenWalk) im_init(&seenLv, 256); seenWalk++; }
static bool seenAt(Level *l, long v) {
  if (l->size <= LV_BIG) return false;
  uint64_t x, w = (seenWalk << 32) | (uint64_t)(v + (1L << 30));
  if (im_find(&seenLv, (uint64_t)l->id, &x) && x >> 32 == (seenWalk & 0xffffffffu) && x >= w) return true;
  im_insert(&seenLv, (uint64_t)l->id, w); return false;
}
/* the time limit of the declaration also holds here (g_deadline): no comparison and no solving of heights runs past it. rl_on is off in some of them */
bool rlRelevel = false;
static inline void lv_tick(void) {
  static uint32_t n = 0;
  if ((++n & 4095) == 0 && g_has_deadline && now_sec() > g_deadline) { rl_on = rlRelevel; raise_timeout(); }
}

Level *lv_mk(int kind, Level *a, Level *b, int p) {
  if (kind != L_PARAM) p = 0;
  if ((lused + 1) * 2 > lcap) {
    uint32_t oc = lcap; Level **ot = ltab;
    lcap = lcap ? 2 * lcap : 4096; ltab = xcalloc(lcap, sizeof(Level *));
    for (uint32_t j = 0; j < oc; j++) if (ot[j]) {
      uint32_t i = lhashL(ot[j]) & (lcap - 1);
      while (ltab[i]) i = (i + 1) & (lcap - 1);
      ltab[i] = ot[j];
    }
    free(ot);
  }
  uint32_t i = lhash(kind, a, b, p) & (lcap - 1);
  for (;;) {
    Level *l = ltab[i];
    if (!l) break;
    if (l->kind == kind && l->a == a && l->b == b && l->p == p) return l;
    i = (i + 1) & (lcap - 1);
  }
  Level *l = palloc(sizeof(Level));
  l->id = lcounter++; l->kind = kind; l->a = a; l->b = b; l->p = p;
  lv_facts(l);
  switch (kind) {
    case L_ZERO: l->hp = false; l->hu = false; break;
    case L_SUCC: l->hp = a->hp; l->hu = a->hu; break;
    case L_MAX: case L_IMAX: case L_DUAL: l->hp = a->hp || b->hp; l->hu = a->hu || b->hu; break;
    case L_PARAM: l->hp = true; l->hu = name_str(p)[0] == '?'; break;
    default: l->hp = true; l->hu = false;
  }
  ltab[i] = l; lused++;
  return l;
}

/* interned lists of levels (the levels of a constant) */
static LevelList **lltab = NULL; static uint32_t llcap = 0, llused = 0;
static uint32_t llhash(Level **ls, int n) {
  uint64_t h = 0x12345 + n;
  for (int i = 0; i < n; i++) h = mix64(h ^ (uint64_t)(ls[i]->id + 1));
  return (uint32_t)h;
}
LevelList *ll_intern(Level **ls, int n) {
  if ((llused + 1) * 2 > llcap) {
    uint32_t oc = llcap; LevelList **ot = lltab;
    llcap = llcap ? 2 * llcap : 4096; lltab = xcalloc(llcap, sizeof(LevelList *));
    for (uint32_t j = 0; j < oc; j++) if (ot[j]) {
      uint32_t i = ot[j]->hash & (llcap - 1);
      while (lltab[i]) i = (i + 1) & (llcap - 1);
      lltab[i] = ot[j];
    }
    free(ot);
  }
  uint32_t h = llhash(ls, n), i = h & (llcap - 1);
  for (;;) {
    LevelList *l = lltab[i];
    if (!l) break;
    if (l->hash == h && l->n == n) {
      int k = 0; while (k < n && l->l[k] == ls[k]) k++;
      if (k == n) return l;
    }
    i = (i + 1) & (llcap - 1);
  }
  LevelList *l = palloc(sizeof(LevelList) + n * sizeof(Level *));
  l->n = n; l->hash = h; memcpy(l->l, ls, n * sizeof(Level *));
  lltab[i] = l; llused++;
  return l;
}

void level_init(void) {
  lv_zero = lv_mk(L_ZERO, NULL, NULL, 0);
  ll_empty = ll_intern(NULL, 0);
  im_init(&eqCache, 4096);
}

static Level *rl_apply(Level *l);
/* heights are built simplified, so that instances of one height are one node */
static Level *hmk(int kind, Level *a, Level *b) {
  if (kind == L_IMAX) {
    if (b->kind == L_ZERO) return b;
    if (b->kind == L_SUCC) kind = L_MAX;
    else if (a->kind == L_ZERO || a == b) return b;
  }
  if (kind == L_MAX) {
    if (a->kind == L_ZERO || a == b) return b;
    if (b->kind == L_ZERO) return a;
  }
  return lv_mk(kind, a, b, 0);
}
/* the results for the big parts of one level, while it is instantiated */
static IMap instBig; static bool instOn = false;
static Level *inst_part1(const LSubst *s, int n, Level *l, bool h);
static Level *inst_part(const LSubst *s, int n, Level *l, bool h) {
  if (!l->hp) return l;
  if (l->size <= LV_BIG) return inst_part1(s, n, l, h);
  uint64_t v, k = 4 * (uint64_t)l->id + (h ? 2 : 1);
  if (im_find(&instBig, k, &v)) return (Level *)(uintptr_t)v;
  Level *r = inst_part1(s, n, l, h); im_insert(&instBig, k, (uint64_t)(uintptr_t)r); return r;
}
static Level *inst_part1(const LSubst *s, int n, Level *l, bool h) {
  switch (l->kind) {
    case L_ZERO: return l;
    case L_SUCC: return lv_mk(L_SUCC, inst_part(s, n, l->a, h), NULL, 0);
    case L_MAX: case L_IMAX: { Level *a = inst_part(s, n, l->a, h); Level *b = inst_part(s, n, l->b, h); return h ? hmk(l->kind, a, b) : lv_mk(l->kind, a, b, 0); }
    default:
      for (int i = 0; i < n; i++) if (s[i].p == l->p) return h ? lv_hgt(s[i].l) : lv_lean(s[i].l);
      return l;
  }
}
static Level *lv_inst1(const LSubst *s, int n, Level *l);
Level *lv_inst(const LSubst *s, int n, Level *l) {
  if (s == rl_strip) return lv_lean(l);
  if (n == 0 || !l->hp) return l;
  if (l->size <= LV_BIG) return lv_inst1(s, n, l);
  bool top = !instOn; uint64_t v;
  if (top) { im_init(&instBig, 256); instOn = true; }
  Level *r;
  if (im_find(&instBig, 4 * (uint64_t)l->id, &v)) r = (Level *)(uintptr_t)v;
  else { r = lv_inst1(s, n, l); im_insert(&instBig, 4 * (uint64_t)l->id, (uint64_t)(uintptr_t)r); }
  if (top) { im_free(&instBig); instOn = false; }
  return r;
}
static Level *lv_inst1(const LSubst *s, int n, Level *l) {
  if (rl_on) {
    if (s == rl_sentinel) return rl_apply(l);
    Level *a = inst_part(s, n, lv_lean(l), false);
    Level *b = inst_part(s, n, lv_hgt(l), true);
    return lv_dual(a, b);
  }
  switch (l->kind) {
    case L_ZERO: return l;
    case L_SUCC: return lv_succ(lv_inst(s, n, l->a));
    case L_MAX: { Level *a = lv_inst(s, n, l->a); Level *b = lv_inst(s, n, l->b); return lv_max(a, b); }
    case L_IMAX: { Level *a = lv_inst(s, n, l->a); Level *b = lv_inst(s, n, l->b); return lv_imax(a, b); }
    default:
      for (int i = 0; i < n; i++) if (s[i].p == l->p) return s[i].l;
      return l;
  }
}

/* params l, with repetitions, in order */
static void params_go(Level *l, int **v, int *n, int *cap) {
  switch (l->kind) {
    case L_ZERO: return;
    case L_DUAL: params_go(l->a, v, n, cap); return;
    case L_SUCC: params_go(l->a, v, n, cap); return;
    case L_MAX: case L_IMAX: params_go(l->a, v, n, cap); params_go(l->b, v, n, cap); return;
    default:
      if (*n == *cap) { int nc = *cap ? 2 * *cap : 8; int *nv = salloc(nc * sizeof(int)); if (*n) memcpy(nv, *v, *n * sizeof(int)); *v = nv; *cap = nc; }
      (*v)[(*n)++] = l->p;
  }
}
int lv_params(Level *l, int **out) { int *v = NULL, n = 0, cap = 0; params_go(l, &v, &n, &cap); *out = v; return n; }

bool lv_isZero(Level *l) { return l->fl & LF_ZERO; }
static bool isNZ(Level *l) { return l->fl & LF_NZ; }
static bool resolved(Level *l) { return lv_isZero(l) || isNZ(l); }
static int unresolvedParam(Level *l) {
  switch (l->kind) {
    case L_PARAM: return l->p;
    case L_MAX: return lv_isZero(l->a) ? unresolvedParam(l->b) : unresolvedParam(l->a);
    case L_IMAX: return unresolvedParam(l->b);
    default: raise_fail("unresolvedParam");
  }
}
/* -1: none */
static int splitParam(Level *l) {
  if (!(l->fl & LF_SPLIT)) return -1;
  switch (l->kind) {
    case L_ZERO: case L_PARAM: return -1;
    case L_SUCC: return splitParam(l->a);
    case L_MAX: { int r = splitParam(l->a); return r >= 0 ? r : splitParam(l->b); }
    default:
      if (resolved(l->b)) { int r = splitParam(l->a); return r >= 0 ? r : splitParam(l->b); }
      return unresolvedParam(l->b);
  }
}
/* names are >= 0; split params are names, so -1 means none */

typedef struct { int p; long k; } LTerm;   /* p = -1: a constant */
typedef struct { LTerm *v; int n, cap; } LTerms;
static void lt_push(LTerms *t, int p, long k) {
  if (t->n == t->cap) { int nc = t->cap ? 2 * t->cap : 8; LTerm *nv = salloc(nc * sizeof(LTerm)); if (t->n) memcpy(nv, t->v, t->n * sizeof(LTerm)); t->v = nv; t->cap = nc; }
  t->v[t->n].p = p; t->v[t->n].k = k; t->n++;
}
static void terms_go(Level *l, long off, LTerms *out) {
  if (seenAt(l, off)) return;
  lv_tick();
  switch (l->kind) {
    case L_ZERO: lt_push(out, -1, off); return;   /* (NONE, 0) shifted by the enclosing succs */
    case L_PARAM: lt_push(out, l->p, off); return;
    case L_SUCC: terms_go(l->a, off + 1, out); return;
    case L_MAX: terms_go(l->a, off, out); terms_go(l->b, off, out); return;
    default:
      if (lv_isZero(l->b)) { lt_push(out, -1, off); return; }
      terms_go(l->a, off, out); terms_go(l->b, off, out); return;
  }
}
static bool dominated(LTerms *ts, LTerm x) {
  if (x.p < 0) {
    if (x.k == 0) return true;
    for (int i = 0; i < ts->n; i++) if (ts->v[i].k >= x.k) return true;
    return false;
  }
  for (int i = 0; i < ts->n; i++) if (ts->v[i].p == x.p && ts->v[i].k >= x.k) return true;
  return false;
}
/* >= 0: a comparison may take so many steps more; then the answer is no (lv_simp, whose result is right with either answer) */
static long leqLeft = -1;
bool lv_leq(Level *a, Level *b) {
  if (leqLeft >= 0) { if (leqLeft == 0) return false; leqLeft--; }
  a = lv_lean(a); b = lv_lean(b);
  lv_tick();
  int p = splitParam(a);
  if (p < 0) p = splitParam(b);
  if (p >= 0) {
    LSubst s0 = { p, lv_zero };
    LSubst s1 = { p, lv_succ(lv_param(p)) };
    Level *a0 = lv_inst(&s0, 1, a), *b0 = lv_inst(&s0, 1, b);
    if (!lv_leq(a0, b0)) return false;
    Level *a1 = lv_inst(&s1, 1, a), *b1 = lv_inst(&s1, 1, b);
    return lv_leq(a1, b1);
  }
  size_t m = smark();
  LTerms ta = {0}, tb = {0};
  newWalk(); terms_go(a, 0, &ta); newWalk(); terms_go(b, 0, &tb);
  bool r = true;
  for (int i = 0; i < ta.n && r; i++) if (!dominated(&tb, ta.v[i])) r = false;
  srelease(m);
  return r;
}
static bool leq_plain(Level *a, Level *b);
/* a height without unknowns. Two such heights that differ make the comparison fail at once: a constraint between them
   could never hold, and two terms of the environment would stay linked as equal after the attempt that asked for it */
static bool fixedHgt(Level *h) { return !(h->fl & LF_OPEN); }
static bool heightsClash(Level *x, Level *y, bool leq) {
  static int off = -1; if (off < 0) off = getenv("MLCHECK_RL_NOFIXED") ? 1 : 0;
  return !off && fixedHgt(x) && fixedHgt(y) && !(leq_plain(x, y) && (leq || leq_plain(y, x)));
}
bool lv_eq(Level *a, Level *b) {
  if (a == b) return true;
  int x = a->id < b->id ? a->id : b->id, y = a->id < b->id ? b->id : a->id;
  uint64_t k = pair_key(x, y), v;
  bool r;
  if (im_find(&eqCache, k, &v)) r = v != 0;
  else { r = lv_leq(a, b) && lv_leq(b, a); im_insert(&eqCache, k, r); }
  /* the constraint is logged on a cache hit too: the earlier one may be of an attempt that was undone, or of another unit */
  if (r && rl_on && (a->kind == L_DUAL || b->kind == L_DUAL) && lv_hgt(a) != lv_hgt(b) && heightsClash(lv_hgt(a), lv_hgt(b), false)) return false;
  if (r && rl_on && (a->kind == L_DUAL || b->kind == L_DUAL) && lv_hgt(a) != lv_hgt(b)) rl_log(0, lv_hgt(a), lv_hgt(b));
  return r;
}
bool lv_eq_quiet(Level *a, Level *b) { a = lv_lean(a); b = lv_lean(b); return a == b || (lv_leq(a, b) && lv_leq(b, a)); }
bool lv_leq_log(Level *a, Level *b) {
  bool r = lv_leq(a, b);
  if (r && rl_on && lv_hgt(a) != lv_hgt(b) && heightsClash(lv_hgt(a), lv_hgt(b), true)) return false;
  if (r && rl_on && lv_hgt(a) != lv_hgt(b)) rl_log(1, lv_hgt(a), lv_hgt(b));
  return r;
}
bool lv_isZeroL(Level *l) { return lv_isZero(l) || lv_leq(l, lv_zero); }

void lv_toString(Str *b, Level *l) {
  if (l->size > 100000) { char m[64]; snprintf(m, sizeof m, l->size >= LV_HUGE ? "(a level of over %u parts)" : "(a level of %u parts)", l->size); str_add(b, m); return; }
  switch (l->kind) {
    case L_DUAL: lv_toString(b, l->a); str_add(b, "|"); lv_toString(b, l->b); return;
    case L_ZERO: str_add(b, "0"); return;
    case L_SUCC: str_add(b, "("); lv_toString(b, l->a); str_add(b, "+1)"); return;
    case L_MAX: str_add(b, "max("); lv_toString(b, l->a); str_add(b, ","); lv_toString(b, l->b); str_add(b, ")"); return;
    case L_IMAX: str_add(b, "imax("); lv_toString(b, l->a); str_add(b, ","); lv_toString(b, l->b); str_add(b, ")"); return;
    default: str_add(b, name_str(l->p));
  }
}

/* ---------------- relevelling: dual levels, unknowns, constraints, least solution ---------------- */
bool rl_on = false;
const LSubst rl_sentinel[1] = {{0, NULL}};
const LSubst rl_strip[1] = {{0, NULL}};

Level *lv_dual(Level *a, Level *h) {
  a = lv_lean(a); h = lv_hgt(h);
  return a == h ? a : lv_mk(L_DUAL, a, h, 0);
}
Level *lv_succ(Level *a) {
  if (a->kind == L_DUAL) return lv_dual(lv_mk(L_SUCC, a->a, NULL, 0), lv_mk(L_SUCC, a->b, NULL, 0));
  return lv_mk(L_SUCC, a, NULL, 0);
}
static Level *lift2(int kind, Level *a, Level *b) {
  if (a->kind == L_DUAL || b->kind == L_DUAL)
    return lv_dual(lv_mk(kind, lv_lean(a), lv_lean(b), 0), hmk(kind, lv_hgt(a), lv_hgt(b)));
  return lv_mk(kind, a, b, 0);
}
Level *lv_max(Level *a, Level *b) { return lift2(L_MAX, a, b); }
Level *lv_imax(Level *a, Level *b) { return lift2(L_IMAX, a, b); }
/* heights: a function space lies one above its domain */
int lv_closedNat(Level *l) {
  switch (l->kind) {
    case L_ZERO: return 0;
    case L_SUCC: { int a = lv_closedNat(l->a); return a < 0 ? -1 : a + 1; }
    case L_MAX: { int a = lv_closedNat(l->a), b = lv_closedNat(l->b); return a < 0 || b < 0 ? -1 : a > b ? a : b; }
    case L_IMAX: { int b = lv_closedNat(l->b); if (b == 0) return 0; int a = lv_closedNat(l->a); return a < 0 || b < 0 ? -1 : a > b ? a : b; }
    default: return -1;
  }
}
bool mono_on = false;
Level *lv_pi(Level *a, Level *b) {
  if (!rl_on) return lv_imax(a, b);
  static int dbgPi = -1; if (dbgPi < 0) dbgPi = getenv("MLCHECK_DBG_NOPI") ? 1 : 0;
  if (mono_on && !dbgPi) {
    /* Type 0 is all of V: a function from a proposition or a small type stays where its values are;
       only a Pi over a proper class goes up */
    int la = lv_closedNat(lv_lean(a));
    if (la >= 0 && la <= 1) return lv_dual(lv_mk(L_IMAX, lv_lean(a), lv_lean(b), 0), lv_hgt(b));
  }
  return lv_dual(lv_mk(L_IMAX, lv_lean(a), lv_lean(b), 0),
                 hmk(L_IMAX, lv_mk(L_SUCC, lv_hgt(a), NULL, 0), lv_hgt(b)));
}

/* EXPOUND_MODE=no-universes, or MLCHECK_RL_STAGES: the universes are strong limit stages inside V, each of cofinality above the size of the
   one below. A function type that is not dependent stays at the higher of the two stages (so does a power
   set); only a dependent product goes above its domain's stage. */
bool rl_stages(void) {
  static int stages = -1; if (stages >= 0) return stages;
  const Mode *m = mode_of("MLCHECK_RL_STAGES", getenv("MLCHECK_RL_STAGES") != NULL, NULL, false);
  if (m->strict) { fprintf(stderr, "EXPOUND_MODE=%s: this solver does not have the rule %s yet\n", m->name, m->rule); exit(2); }
  mode_use(m); return stages = m->stages;
}
/* MLCHECK_RL_STRICT (experiment 3): every function type sits one stage above BOTH constituents,
   succ(max(hgt_a,hgt_b)), except one whose RESULT is a proposition (impredicative Prop) stays Prop.
   We reuse the base rule's height as the imax guard: it is 0 exactly for a proposition (statically and
   parametrically), so Set A = A -> Prop (codomain Prop : Type) is lifted while (x:A) -> (P x : Prop) is not. */
static uint8_t *strictSet = NULL; static int strictCap = 0;
/* MLCHECK_RL_STRICT: unset = off; "1" = every declaration (experiment 3 as run); otherwise a file of
   declaration names, and the strict rule applies only while solving one of them (the declaration being
   solved is rl_owner). The rest keep the base stage rule, so a subgraph can be tried strict while its
   boundary stays at the levels the base rule solved. */
bool rl_strict(void) {
  extern int rl_owner;
  static int mode = -1;
  if (mode < 0) {
    const char *e = getenv("MLCHECK_RL_STRICT");
    if (!e) mode = 0;
    else if (strcmp(e, "1") == 0) mode = 1;
    else {
      FILE *in = fopen(e, "rb");
      if (!in) { printf("MLCHECK_RL_STRICT: cannot read %s\n", e); exit(1); }
      strictCap = 1 << 20; strictSet = xcalloc(strictCap, 1);
      char *line = xmalloc(1 << 16);
      while (fgets(line, 1 << 16, in)) {
        size_t n = strlen(line); while (n && (line[n - 1] == '\n' || line[n - 1] == '\r')) line[--n] = 0;
        if (!n) continue;
        int id = name_intern(line);
        if (id >= strictCap) { int nc = strictCap; while (nc <= id) nc *= 2; strictSet = xrealloc(strictSet, nc); memset(strictSet + strictCap, 0, nc - strictCap); strictCap = nc; }
        strictSet[id] = 1;
      }
      free(line); fclose(in); mode = 2;
    }
  }
  if (mode == 1) return true;
  if (mode == 2) return rl_owner >= 0 && rl_owner < strictCap && strictSet[rl_owner];
  return false;
}
Level *lv_pi2(Level *a, Level *b, bool dep) {
  Level *base = (rl_on && rl_stages() && !dep)
      ? lv_dual(lv_mk(L_IMAX, lv_lean(a), lv_lean(b), 0), hmk(L_IMAX, lv_hgt(a), lv_hgt(b)))
      : lv_pi(a, b);
  if (rl_on && rl_stages() && rl_strict())
    /* proved plain-HOL rule: a function type sits above its DOMAIN, not its codomain:
       imax(a+1, hgt(base)) = max(a+1, b) for a proper codomain, and stays a proposition when the
       codomain is one (hgt(base) is then zero, so imax(_, 0) = 0). Was SUCC(max(a,b)) = max(a,b)+1,
       which also sat above the codomain and asked for one stage more than the model proves. */
    return lv_dual(lv_lean(base),
                   hmk(L_IMAX, lv_mk(L_SUCC, lv_hgt(a), NULL, 0),
                               lv_hgt(base)));
  return base;
}

/* unknowns: parameters named ?n; their index in the solver's arrays */
typedef struct { LTerm *v; int n, cap; } NF;
static IMap unkIdx; static bool unkInit = false;
static NF *sol = NULL; static int nunk = 0, capunk = 0;
static long unkCounter = 0;
bool rl_recycle = false;
static int *seedOf = NULL; static int nseedOf = 0; static uint8_t *seedUp = NULL;   /* height polymorphism, see rl_seed */
typedef struct { int kind; Level *l, *r; int site, owner; } Con;
int rl_site = -1, rl_owner = -1;
bool rl_wantBlame = false;
static Con *cons = NULL; static long ncons = 0, capcons = 0;
long rl_mark(void) { return ncons; }
/* rl_commit: a result that later checks reuse without running again (a link between two classes
   of convertible terms) was stored: the constraints so far stay, though an enclosing attempt
   fails. MLCHECK_RL_NOCOMMIT=1: as before (unsound: a reused equation without its constraint) */
static long rlFloor = 0;
void rl_commit(void) { static int off = -1; if (off < 0) off = getenv("MLCHECK_RL_NOCOMMIT") ? 1 : 0; if (rl_on && !off) rlFloor = ncons; }
void rl_undo(long m) { if (m < rlFloor) m = rlFloor; if (rl_on && m < ncons) { extern bool g_ctrace; if (g_ctrace) printf("UNDO %ld (%ld) floor %ld\n", m, ncons, rlFloor); ncons = m; } }
static IMap applyMemo; static Level **solLevel = NULL;
/* unknowns of earlier units stay in terms that the caches keep: they stand for their solutions */
static Level **frozen = NULL; static long nfrozen = 0, capfrozen = 0; static long curBase = 0;

static Level **atoms = NULL; static int natoms = 0, capatoms = 0; static IMap atomIdx; static bool atomInit = false;   /* see atomOf */
static long *lastCon = NULL; static int capLastCon = 0; static long curCon = -1;
int rl_nunknowns(void) { return nunk; }
long rl_nconstraints(void) { return ncons; }
bool rl_late = false; static double rlLeft = 0;   /* see inTime */
static double rl_seconds(void) { static double t = -1; if (t < 0) { const char *e = getenv("MLCHECK_RL_SECONDS"); t = e ? atof(e) : cfg.declTime; } return t; }
/* MLCHECK_RL_LASTSECS: at least s more seconds, for the solve without free levels after those took the time */
void rl_moreTime(double s) { if (rl_late || rlLeft < s) { rlLeft = s; rl_late = false; } }
void rl_begin(void) {
  rlLeft = rl_seconds(); rl_late = false;
  { extern void clearPadTy(void); clearPadTy(); }   /* types kept for the unknowns before */
  { extern void cert_unit(void); cert_unit(); }
  if (!unkInit) { im_init(&unkIdx, 1024); im_init(&applyMemo, 1024); unkInit = true; }
  im_clear(&applyMemo);
  if (rl_recycle) unkCounter = 0;
  else if (curBase + nunk > capfrozen) { capfrozen = capfrozen ? 2 * capfrozen : 4096; while (curBase + nunk > capfrozen) capfrozen *= 2; frozen = xrealloc(frozen, capfrozen * sizeof(Level *)); }
  if (!rl_recycle) {
    for (int i = 0; i < nunk; i++) frozen[curBase + i] = solLevel ? solLevel[i] : lv_zero;
    nfrozen = curBase + nunk; curBase = nfrozen;
  }
  for (int i = 0; i < nunk; i++) { free(sol[i].v); sol[i].v = NULL; sol[i].n = sol[i].cap = 0; }
  for (int i = 0; i < capLastCon; i++) lastCon[i] = -1;
  nunk = 0; ncons = 0; rlFloor = 0;
  if (atomInit) im_clear(&atomIdx); natoms = 0;   /* the depth counts for new atoms (rl_fix): not those of earlier units */
  free(seedOf); seedOf = NULL; nseedOf = 0;
  free(solLevel); solLevel = NULL;
}
static Level *newUnknown(void) {
  char nm[32]; snprintf(nm, sizeof nm, "?%ld", unkCounter++);
  int p = name_intern(nm);
  if (nunk == capunk) { int nc = capunk ? 2 * capunk : 256; sol = xrealloc(sol, nc * sizeof(NF)); memset(sol + capunk, 0, (nc - capunk) * sizeof(NF)); capunk = nc; }
  { uint64_t v0; if (!rl_recycle || !im_find(&unkIdx, (uint64_t)p, &v0)) im_insert(&unkIdx, (uint64_t)p, (uint64_t)(curBase + nunk)); }
  nunk++;
  return lv_param(p);
}
/* the index of a current unknown, -1 otherwise; frozenOf: the solution of an earlier one, or NULL */
static int unkOf(int p) { uint64_t v; return im_find(&unkIdx, (uint64_t)p, &v) && (long)v >= curBase && (long)v - curBase < nunk ? (int)((long)v - curBase) : -1; }
static Level *frozenOf(int p) { uint64_t v; return im_find(&unkIdx, (uint64_t)p, &v) && (long)v < curBase ? frozen[v] : NULL; }
Level *rl_source(Level *l) {
  if (!rl_on || lv_isZero(l)) return l;
  static int dbgSrc = -1; if (dbgSrc < 0) dbgSrc = getenv("MLCHECK_DBG_NOSRC") ? 1 : 0;
  if (mono_on && !dbgSrc) {
    int k = lv_closedNat(l);
    if (k >= 0 && k <= 1) return l;   /* Prop and Type 0 are as in Lean */
    if (k > 1) return lv_dual(l, lv_mk(L_MAX, newUnknown(), l, 0));   /* not zero: a plain maximum, no atom for the solver */
  }
  return lv_dual(l, lv_mk(L_IMAX, newUnknown(), l, 0));
}
Level *rl_source_max(Level *l) {
  if (!rl_on) return l;
  /* also for a level that is zero: the parameter only occurs under a successor */
  if (lv_isZero(l)) return lv_dual(l, newUnknown());
  return lv_dual(l, lv_mk(L_MAX, newUnknown(), l, 0));
}
/* Mechanical fix: only under the strict switch, a declared sort (the sort of a structure or inductive
   type, or a fixed type) may sit above its written offset, as high as the constraints need. The height
   becomes a fresh unknown kept at or above the written one, so the least solution raises it only when a
   field or use demands it; with the switch off the sort is exactly what it was. */
Level *rl_raiseSort(Level *l) {
  static int off = -1; if (off < 0) off = getenv("MLCHECK_RL_NORAISE") ? 1 : 0;
  if (off || !rl_on || !rl_stages() || !rl_strict() || !l || l->kind != L_DUAL) return l;
  /* imax keeps a proposition a proposition: its height is zero and imax(?, 0) stays zero */
  return lv_dual(lv_lean(l), hmk(L_IMAX, newUnknown(), lv_hgt(l)));
}
/* the same for a field or binder sort inside a declaration, switched off on its own with
   MLCHECK_RL_NOFIELDRAISE so it can be tried apart from the result-sort raise */
Level *rl_raiseField(Level *l) {
  static int off = -1; if (off < 0) off = getenv("MLCHECK_RL_NOFIELDRAISE") ? 1 : 0;
  return off ? l : rl_raiseSort(l);
}
void rl_log(int kind, Level *l, Level *r) {
  if (ncons == capcons) { capcons = capcons ? 2 * capcons : 4096; cons = xrealloc(cons, capcons * sizeof(Con)); }
  cons[ncons].kind = kind; cons[ncons].l = l; cons[ncons].r = r; cons[ncons].site = rl_site; cons[ncons].owner = rl_owner; ncons++;
  { extern bool g_ctrace; if (g_ctrace) { Str x; str_init(&x); lv_toString(&x, l); str_add(&x, kind ? " <= " : " = "); lv_toString(&x, r); printf("CON %ld %s\n", ncons - 1, x.s); str_free(&x); } }
}

/* a term of a normal form: a parameter (p >= 0), the constant (p = -1), or an atom (p <= -2): an
   imax whose second part can be zero, kept as it is so that it vanishes where Lean's does */
/* nesting of atoms: a cycle through imax(?x, l) nests them without raising any numeral */
static int *atomDepth = NULL; static int atomDeepest = 0;
static int atomOf(Level *l, int depth) {
  if (!atomInit) { im_init(&atomIdx, 256); atomInit = true; }
  uint64_t v;
  if (im_find(&atomIdx, (uint64_t)l->id, &v)) return -2 - (int)v;
  if (natoms == capatoms) { capatoms = capatoms ? 2 * capatoms : 64; atoms = xrealloc(atoms, capatoms * sizeof(Level *)); atomDepth = xrealloc(atomDepth, capatoms * sizeof(int)); }
  atomDepth[natoms] = depth; if (depth > atomDeepest) atomDeepest = depth;
  atoms[natoms] = l; im_insert(&atomIdx, (uint64_t)l->id, (uint64_t)natoms);
  return -2 - natoms++;
}
static bool nf_add(NF *f, int p, long k) {
  for (int i = 0; i < f->n; i++) if (f->v[i].p == p) { if (f->v[i].k >= k) return false; f->v[i].k = k; return true; }
  if (f->n == f->cap) { f->cap = f->cap ? 2 * f->cap : 4; f->v = xrealloc(f->v, f->cap * sizeof(LTerm)); }
  f->v[f->n].p = p; f->v[f->n].k = k; f->n++;
  return true;
}
static Level *nf_level(const NF *f);
/* monomorphic mode: a Lean level parameter that is left stands for the large levels only, so it is not zero
   (seeds $n and unknowns ?n are heights and can be) */
static bool leanParam(int p) { const char *s = name_str(p); return s[0] != '?' && s[0] != '$'; }
static bool monoNZ(Level *l) { return l->fl & LF_MONONZ; }
/* the value of a height expression under the current solution, as a maximum of parameter + offset
   and constant terms; imax as max unless its second part is zero (the exact check comes after) */
/* what the big parts of a height come to, until the solution changes (nf_forget) */
static IMap nfBig; static bool nfBigInit = false; static NF *nfOf = NULL; static int nnfOf = 0, capnfOf = 0;
static void nf_forget(void) {
  if (!nfBigInit) { im_init(&nfBig, 256); nfBigInit = true; }
  if (nnfOf == 0) return;
  for (int i = 0; i < nnfOf; i++) free(nfOf[i].v);
  nnfOf = 0; im_clear(&nfBig);
}
static void nf_addAll(NF *out, const NF *f, long off) { for (int i = 0; i < f->n; i++) nf_add(out, f->v[i].p, f->v[i].k + off); }
static void nf_eval1(Level *h, long off, NF *out);
static void nf_eval(Level *h, long off, NF *out) {
  lv_tick();
  if (h->size <= LV_BIG) { nf_eval1(h, off, out); return; }
  uint64_t v;
  if (!im_find(&nfBig, (uint64_t)h->id, &v)) {
    NF f = {0}; nf_eval1(h, 0, &f);
    if (nnfOf == capnfOf) { capnfOf = capnfOf ? 2 * capnfOf : 64; nfOf = xrealloc(nfOf, capnfOf * sizeof(NF)); }
    v = (uint64_t)nnfOf; nfOf[nnfOf++] = f; im_insert(&nfBig, (uint64_t)h->id, v);
  }
  nf_addAll(out, &nfOf[v], off);
}
static void nf_eval1(Level *h, long off, NF *out) {
  switch (h->kind) {
    case L_ZERO: nf_add(out, -1, off); return;
    case L_SUCC: nf_eval(h->a, off + 1, out); return;
    case L_MAX: nf_eval(h->a, off, out); nf_eval(h->b, off, out); return;
    case L_IMAX: {
      if (lv_isZero(h->b)) { nf_add(out, -1, off); return; }
      NF nb = {0}; nf_eval(h->b, 0, &nb);
      bool pos = false, zero = true;
      for (int i = 0; i < nb.n; i++) { if (nb.v[i].k > 0) pos = true; if (nb.v[i].p != -1 || nb.v[i].k > 0) zero = false; }
      if (zero) { free(nb.v); nf_add(out, -1, off); return; }
      if (!pos && mono_on) { if (monoNZ(h->b)) pos = true; for (int i = 0; i < nb.n && !pos; i++) if (nb.v[i].p >= 0 && leanParam(nb.v[i].p)) pos = true; }
      if (pos) { nf_eval(h->a, off, out); nf_addAll(out, &nb, off); free(nb.v); return; }   /* not h->b again: that doubles with each imax inside another */
      NF na = {0}; nf_eval(h->a, 0, &na);
      Level *la = nf_level(&na), *lb = nf_level(&nb);
      int dep = 0;
      for (int i = 0; i < na.n; i++) if (na.v[i].p <= -2 && atomDepth[-2 - na.v[i].p] > dep) dep = atomDepth[-2 - na.v[i].p];
      for (int i = 0; i < nb.n; i++) if (nb.v[i].p <= -2 && atomDepth[-2 - nb.v[i].p] > dep) dep = atomDepth[-2 - nb.v[i].p];
      if (lv_isZero(la)) nf_addAll(out, &nb, off);
      free(na.v); free(nb.v);
      if (lv_isZero(la)) return;
      nf_add(out, atomOf(lv_mk(L_IMAX, la, lb, 0), dep + 1), off);
      return;
    }
    case L_PARAM: {
      int u = unkOf(h->p);
      if (u < 0) { Level *fz = frozenOf(h->p); if (fz) nf_eval(fz, off, out); else nf_add(out, h->p, off); return; }
      if (sol[u].n == 0) { nf_add(out, -1, off); return; }
      for (int i = 0; i < sol[u].n; i++) nf_add(out, sol[u].v[i].p, sol[u].v[i].k + off);
      return;
    }
    default: raise_fail("nf_eval: a pair inside a height");
  }
}
static Level *term_level(LTerm x) {
  Level *t = x.p == -1 ? lv_zero : x.p >= 0 ? lv_param(x.p) : atoms[-2 - x.p];
  for (long k = 0; k < x.k; k++) t = lv_mk(L_SUCC, t, NULL, 0);
  return t;
}
static bool nf_dominated(const NF *f, LTerm x) {
  bool hasAtom = x.p <= -2;
  for (int i = 0; i < f->n && !hasAtom; i++) if (f->v[i].p <= -2) hasAtom = true;
  if (hasAtom) {
    for (int i = 0; i < f->n; i++) if (f->v[i].p == x.p && f->v[i].k >= x.k) return true;
    bool saved = rl_on; rl_on = false;
    bool r = lv_leq(term_level(x), nf_level(f));
    rl_on = saved;
    return r;
  }
  if (x.p < 0) {
    if (x.k == 0) return true;
    for (int i = 0; i < f->n; i++) if (f->v[i].k >= x.k) return true;
    return false;
  }
  for (int i = 0; i < f->n; i++) if (f->v[i].p == x.p && f->v[i].k >= x.k) return true;
  return false;
}
static bool hasUnknown(Level *h) {
  if (!h->hu || seenAt(h, 0)) return false;
  switch (h->kind) {
    case L_SUCC: return hasUnknown(h->a);
    case L_MAX: case L_IMAX: return hasUnknown(h->a) || hasUnknown(h->b);
    case L_PARAM: return unkOf(h->p) >= 0;
    default: return false;
  }
}
static void blame_note(int u);
static bool hasLeanParam(Level *h, int p) {
  if (!h->hp || seenAt(h, 0)) return false;
  switch (h->kind) {
    case L_SUCC: return hasLeanParam(h->a, p);
    case L_MAX: case L_IMAX: return hasLeanParam(h->a, p) || hasLeanParam(h->b, p);
    case L_PARAM: return h->p == p;
    default: return false;
  }
}
/* does h reach, through successors and first choices, an unknown in the place imax(?x, l)? */
static bool sortLikeUnk(Level *h) {
  if (!h->hu || seenAt(h, 0)) return false;
  switch (h->kind) {
    case L_SUCC: return sortLikeUnk(h->a);
    case L_IMAX: if (h->a->kind == L_PARAM && unkOf(h->a->p) >= 0) return true; return sortLikeUnk(h->a) || sortLikeUnk(h->b);
    case L_MAX: return sortLikeUnk(h->a) || sortLikeUnk(h->b);
    default: return false;
  }
}
/* Guided solving (MLCHECK_RL_GUIDE, on by default; 0: off). The least-solution iteration has a choice
   where the right side of a constraint is a maximum with unknowns in both parts, and a wrong choice makes
   the heights grow without bound or contradicts a later constraint though a solution exists. When a part
   of a unit fails, a guide is computed: numbers gval[u] for its unknowns (Lean parameters taken as 0),
   the greatest values below a cap that satisfy the constraints, found by lowering (the constraints all
   have the form "term <= maximum of terms", whose solutions are closed under pointwise maximum). The
   iteration is then run again, and at a choice takes the part that covers the need under the guide.
   The guide is only a heuristic: the result is checked as before. */
static long *gval = NULL; static bool gOn = false, gFail = false;
static long g_cap = 24;
/* the values of the big parts, until a gval changes (gWalk) */
static IMap gBig; static uint64_t gWalk = 0;
static void g_new(void) { if (!gWalk) im_init(&gBig, 256); gWalk++; }
static long g_eval1(Level *h);
static long g_eval(Level *h) {
  if (h->size <= LV_BIG) return g_eval1(h);
  uint64_t v;
  if (im_find(&gBig, (uint64_t)h->id, &v) && v >> 32 == (gWalk & 0xffffffffu)) return (long)(v & 0xffffffffu);
  lv_tick();
  long r = g_eval1(h); im_insert(&gBig, (uint64_t)h->id, (gWalk << 32) | (uint64_t)r); return r;
}
static long g_eval1(Level *h) {
  switch (h->kind) {
    case L_ZERO: return 0;
    case L_SUCC: return g_eval(h->a) + 1;
    case L_MAX: { long a = g_eval(h->a), b = g_eval(h->b); return a > b ? a : b; }
    case L_IMAX: { long b = g_eval(h->b); if (b == 0 && !(mono_on && monoNZ(h->b))) return 0; long a = g_eval(h->a); return a > b ? a : b; }
    case L_PARAM: {
      int u = unkOf(h->p);
      if (u >= 0) return gval[u];
      Level *fz = frozenOf(h->p); return fz ? g_eval(fz) : 0;
    }
    default: return 0;
  }
}
/* lowers the unknowns of l so that its value is at most bound; false: nothing changed */
static bool g_lower(Level *l, long bound) {
  if (seenAt(l, -bound)) return false;
  switch (l->kind) {
    case L_ZERO: if (bound < 0) gFail = true; return false;
    case L_SUCC: return g_lower(l->a, bound - 1);
    case L_MAX: { bool a = g_lower(l->a, bound); bool b = g_lower(l->b, bound); return a || b; }
    case L_IMAX: {
      bool b = g_lower(l->b, bound);
      if (g_eval(l->b) == 0 && !(mono_on && monoNZ(l->b))) return b;
      bool a = g_lower(l->a, bound); return a || b;
    }
    case L_PARAM: {
      int u = unkOf(l->p);
      if (u < 0) { if (g_eval(l) > bound) gFail = true; return false; }
      if (gval[u] <= bound) return false;
      if (bound < 0) { gFail = true; return false; }
      gval[u] = bound; g_new(); return true;
    }
    default: return false;
  }
}
static bool g_compute(long lo, long hi, const long *ord) {
  gval = xrealloc(gval, (nunk ? nunk : 1) * sizeof(long));
  for (int u = 0; u < nunk; u++) gval[u] = g_cap;
  g_new();
  gFail = false;
  bool changed = true; long rounds = 0;
  while (changed && !gFail) {
    if (++rounds > 4000) return false;
    changed = false;
    for (long q = lo; q < hi && !gFail; q++) {
      Con *c = &cons[ord[q]];
      lv_tick();
      long l = g_eval(c->l), r = g_eval(c->r); newWalk();
      if (l > r && g_lower(c->l, r)) changed = true;
      newWalk();
      if (c->kind == 0 && r > l && g_lower(c->r, l)) changed = true;
    }
  }
  return !gFail;
}
static bool noCross(void) { static int off = -1; if (off < 0) off = getenv("MLCHECK_RL_NOCROSS") != NULL; return off; }
/* MLCHECK_RL_SEEDGUIDE=1. noSeed[u]: some constraint keeps unknown u below a level that has no unknown which could take a free
   level (max(?u, ?v) = 0), so no free level can be in its solution. In max(?u, ?w) the free level then goes to ?w. */
static bool seedGuide(void) { static int on = -1; if (on < 0) on = getenv("MLCHECK_RL_SEEDGUIDE") ? 1 : 0; return on; }
static uint8_t *noSeed = NULL; static bool noSeedOn = false, noSeedCh;
static bool takesSeed(Level *h) {
  if (!h->hu || seenAt(h, 0)) return false;
  switch (h->kind) {
    case L_SUCC: return takesSeed(h->a);
    case L_MAX: case L_IMAX: return takesSeed(h->a) || takesSeed(h->b);
    case L_PARAM: { int u = unkOf(h->p); return u >= 0 && !noSeed[u]; }
    default: return false;
  }
}
static void markNoSeed(Level *h) {
  if (!h->hu || seenAt(h, 0)) return;
  switch (h->kind) {
    case L_SUCC: markNoSeed(h->a); return;
    case L_MAX: case L_IMAX: markNoSeed(h->a); markNoSeed(h->b); return;
    case L_PARAM: { int u = unkOf(h->p); if (u >= 0 && !noSeed[u]) { noSeed[u] = 1; noSeedCh = true; } return; }
    default: return;
  }
}
static bool needsSeed(const NF *need) {
  for (int i = 0; i < need->n; i++) if (need->v[i].p >= 0) for (int u = 0; u < nseedOf; u++) if (seedOf[u] == need->v[i].p) return true;
  return false;
}
static void noSeedCompute(void) {
  noSeedOn = seedGuide() && seedOf; if (!noSeedOn) return;
  noSeed = xrealloc(noSeed, nunk + 1); memset(noSeed, 0, nunk + 1);
  do {
    noSeedCh = false;
    for (long i = 0; i < ncons; i++) {
      newWalk(); if (!takesSeed(cons[i].r)) { newWalk(); markNoSeed(cons[i].l); }
      newWalk(); if (cons[i].kind == 0 && !takesSeed(cons[i].l)) { newWalk(); markNoSeed(cons[i].r); }
    }
  } while (noSeedCh);
}
/* raise an unknown of r so that r covers the terms of need, lowered by shift */
static bool nf_raise(Level *r, const NF *need, long shift, bool *changed) {
  switch (r->kind) {
    case L_SUCC: return nf_raise(r->a, need, shift + 1, changed);
    case L_MAX: case L_IMAX: {
      /* either part would do: the unknown of a sort or of a sort-like level (imax(?x, l)) before
         that of a type former's level (max(?y, l)), which would change the type everywhere */
      newWalk(); bool ua = hasUnknown(r->a); newWalk(); bool ub = hasUnknown(r->b);
      if (noSeedOn && ua && ub && needsSeed(need)) {
        newWalk(); bool ta = takesSeed(r->a); newWalk(); bool tb = takesSeed(r->b);
        if (ta && !tb) return nf_raise(r->a, need, shift, changed);
        if (tb && !ta) return nf_raise(r->b, need, shift, changed);
      }
      if (gOn && ua && ub) {
        long nv = 0;
        for (int i = 0; i < need->n; i++) if (need->v[i].k - shift > nv) nv = need->v[i].k - shift;
        bool okA = g_eval(r->a) >= nv, okB = g_eval(r->b) >= nv;
        if (okA && !okB) return nf_raise(r->a, need, shift, changed);
        if (okB && !okA) return nf_raise(r->b, need, shift, changed);
      }
      /* stage model: a place that belongs to a Lean parameter p (max(?x, p)) is not raised to p + k when the
         other part belongs to another parameter: max(?y, q) takes it, so that e.g. the objects of a category
         end up one stage above the index type of a sum and not the index type above itself (a cycle) */
      if (ua && ub && rl_stages() && !noCross()) {
        bool inA = false, inB = false;
        for (int i = 0; i < need->n; i++) if (need->v[i].p >= 0 && leanParam(need->v[i].p) && need->v[i].k - shift > 0) {
          newWalk(); if (hasLeanParam(r->a, need->v[i].p)) inA = true;
          newWalk(); if (hasLeanParam(r->b, need->v[i].p)) inB = true;
        }
        if (inA && !inB) return nf_raise(r->b, need, shift, changed);
        if (inB && !inA) return nf_raise(r->a, need, shift, changed);
      }
      newWalk();
      if (ua && ub && !sortLikeUnk(r->a) && (newWalk(), sortLikeUnk(r->b))) return nf_raise(r->b, need, shift, changed);
      if (ua) return nf_raise(r->a, need, shift, changed);
      return nf_raise(r->b, need, shift, changed);
    }
    case L_PARAM: {
      int u = unkOf(r->p);
      if (u < 0) return false;
      for (int i = 0; i < need->n; i++) {
        long k = need->v[i].k - shift;
        if (need->v[i].p == -1) { if (k > 0 && nf_add(&sol[u], -1, k)) { *changed = true; blame_note(u); } }
        else if (nf_add(&sol[u], need->v[i].p, k > 0 ? k : 0)) { *changed = true; blame_note(u); }
      }
      return true;
    }
    default: return false;
  }
}
static long rl_bound = 64;
/* MLCHECK_RL_FAILKEEP: diagnostic. When a unit fails (cycle or timeout), freeze its unknowns at the
   solver's best-effort partial solution instead of zero, so that a declaration above it is not forced
   to fail merely because a dependency below was set to zero. Default off: the behaviour is unchanged. */
static int rl_failkeep(void) { static int f = -1; if (f < 0) f = getenv("MLCHECK_RL_FAILKEEP") ? 1 : 0; return f; }
/* blame: the constraint that last raised each unknown (index, and whether as its reverse) */
static void blame_note(int u) {
  if (u >= capLastCon) { int nc = capLastCon ? capLastCon : 256; while (nc <= u) nc *= 2; lastCon = xrealloc(lastCon, nc * sizeof(long)); for (int i = capLastCon; i < nc; i++) lastCon[i] = -1; capLastCon = nc; }
  lastCon[u] = curCon;
}
/* one constraint l <= r: 0 holds, 1 raised, 2 cannot be made to hold */
static int con_le(Level *l, Level *r) {
  NF a = {0}, b = {0}, need = {0};
  nf_forget(); nf_eval(l, 0, &a); nf_eval(r, 0, &b);
  for (int i = 0; i < a.n; i++) if (!nf_dominated(&b, a.v[i])) nf_add(&need, a.v[i].p, a.v[i].k);
  int res = 0;
  if (need.n) { bool ch = false; res = nf_raise(r, &need, 0, &ch) ? (ch ? 1 : 0) : 2; }
  free(a.v); free(b.v); free(need.v);
  return res;
}
static Level *nf_level(const NF *f) {
  Level *acc = NULL;
  for (int i = 0; i < f->n; i++) {
    Level *t = term_level(f->v[i]);
    acc = acc ? lv_mk(L_MAX, acc, t, 0) : t;
  }
  return acc ? acc : lv_zero;
}
static Level *apply_h(Level *h) {
  if (!h->hp) return h;
  uint64_t v;
  if (im_find(&applyMemo, (uint64_t)h->id, &v)) return (Level *)(uintptr_t)v;
  Level *r;
  switch (h->kind) {
    case L_SUCC: r = lv_mk(L_SUCC, apply_h(h->a), NULL, 0); break;
    case L_MAX: case L_IMAX: { Level *a = apply_h(h->a); Level *b = apply_h(h->b); r = lv_mk(h->kind == L_IMAX && mono_on && monoNZ(b) ? L_MAX : h->kind, a, b, 0); break; }
    case L_PARAM: { int u = unkOf(h->p); if (u >= 0) r = solLevel[u]; else { Level *fz = frozenOf(h->p); r = fz ? fz : h; } break; }
    default: r = h;
  }
  im_insert(&applyMemo, (uint64_t)h->id, (uint64_t)(uintptr_t)r);
  return r;
}
static Level *rl_apply(Level *l) {
  if (l->kind != L_DUAL) return l;
  if (!solLevel) { solLevel = xmalloc((nunk ? nunk : 1) * sizeof(Level *)); for (int u = 0; u < nunk; u++) solLevel[u] = lv_zero; }
  return lv_dual(l->a, apply_h(l->b));
}
static long maxK(int u) { long m = 0; for (int j = 0; j < sol[u].n; j++) if (sol[u].v[j].k > m) m = sol[u].v[j].k; return m; }
static void maxUnk(Level *h, int *best, long *bk) {
  if (!h->hp || seenAt(h, 0)) return;
  switch (h->kind) {
    case L_SUCC: maxUnk(h->a, best, bk); return;
    case L_MAX: case L_IMAX: maxUnk(h->a, best, bk); maxUnk(h->b, best, bk); return;
    case L_PARAM: { int u = unkOf(h->p); if (u >= 0 && maxK(u) > *bk) { *bk = maxK(u); *best = u; } return; }
    default: return;
  }
}
/* MLCHECK_RL_DUMP of a unit whose heights grow without bound: the constraints that raised the
   highest unknown, and before it the highest unknown they read, for a few steps */
static void rl_blameFrom(int u);
static void rl_blame(void) {
  int u = -1; long bk = rl_bound;
  for (int i = 0; i < nunk; i++) if (maxK(i) > bk) { bk = maxK(i); u = i; }
  if (u < 0) {
    /* no numeral past the bound: the unknown with the most nested atom */
    int bd = 0;
    for (int i = 0; i < nunk; i++) for (int j = 0; j < sol[i].n; j++) if (sol[i].v[j].p <= -2 && atomDepth[-2 - sol[i].v[j].p] > bd) { bd = atomDepth[-2 - sol[i].v[j].p]; u = i; }
  }
  if (u < 0) return;
  printf("      the cycle, from the highest unknown back:\n");
  rl_blameFrom(u);
}
static void rl_blameFrom(int u) {
  for (int step = 0; step < 12 && u >= 0 && u < capLastCon && lastCon[u] >= 0; step++) {
    Con *c = &cons[lastCon[u]];
    Str b; str_init(&b);
    lv_toString(&b, c->l); str_add(&b, c->kind == 0 ? "  =  " : "  <=  "); lv_toString(&b, c->r);
    printf("        ?%ld raised by: %s      @ %s  in %s\n", curBase + u, b.s, c->site >= 0 ? name_str(c->site) : "-", c->owner >= 0 ? name_str(c->owner) : "-"); str_free(&b);
    int nu = -1; long nk = -1;
    newWalk(); maxUnk(c->l, &nu, &nk); newWalk(); maxUnk(c->r, &nu, &nk);
    /* the other side's highest unknown */
    int best = -1; long bestk = -1;
    int a = -1; long ak = -1; newWalk(); maxUnk(c->l, &a, &ak);
    int d = -1; long dk = -1; newWalk(); maxUnk(c->r, &d, &dk);
    if (a >= 0 && a != u) { best = a; bestk = ak; }
    if (d >= 0 && d != u && dk > bestk) { best = d; bestk = dk; }
    u = best;
  }
}
void rl_dump(void) {
  rl_blame();
  if (getenv("MLCHECK_RL_BLAMEONLY")) return;
  for (long i = 0; i < ncons; i++) {
    Str b; str_init(&b);
    lv_toString(&b, cons[i].l); str_add(&b, cons[i].kind == 0 ? "  =  " : "  <=  "); lv_toString(&b, cons[i].r);
    printf("      %s      @ %s\n", b.s, cons[i].site >= 0 ? name_str(cons[i].site) : "-"); str_free(&b);
  }
  for (int u = 0; u < nunk; u++) if (sol[u].n) {
    Str b; str_init(&b); lv_toString(&b, solLevel ? solLevel[u] : lv_zero);
    printf("      ?%ld := %s\n", curBase + u, b.s); str_free(&b);
  }
}
/* height polymorphism: seedOf[u] is a level parameter that starts the solution of unknown u (-1: none), so
   that the solution is the least one above the parameter, for every value of it */
/* raises the solution until every constraint holds; true: the heights grow without bound.
   fixOrd: only the constraints fixOrd[fixLo..fixHi) (one part of a unit) */
static long *fixOrd = NULL, fixLo = 0, fixHi = 0;
static bool rl_fix(void) {
  bool changed = true; bool cyc = false;
  static long maxRounds = -1;   /* MLCHECK_RL_ROUNDS: nested atoms can grow with no numeral passing rl_bound */
  if (maxRounds < 0) { const char *e = getenv("MLCHECK_RL_ROUNDS"); maxRounds = e ? atol(e) : 200; }
  static int maxDepth = -1;     /* MLCHECK_RL_ATOMDEPTH */
  if (maxDepth < 0) { const char *e = getenv("MLCHECK_RL_ATOMDEPTH"); maxDepth = e ? atoi(e) : 6; }
  long rounds = 0;
  atomDeepest = 0;
  noSeedCompute();
  if (seedOf) for (int u = 0; u < nunk && u < nseedOf; u++) if (seedOf[u] >= 0) nf_add(&sol[u], seedOf[u], seedUp ? seedUp[u] : 0);
  while (changed && !cyc) {
    if (++rounds > maxRounds || atomDeepest > maxDepth) { cyc = true; break; }
    changed = false;
    for (long q = fixOrd ? fixLo : 0; q < (fixOrd ? fixHi : ncons); q++) {
      long i = fixOrd ? fixOrd[q] : q;
      curCon = i;
      if (atomDeepest > maxDepth) break;
      if (con_le(cons[i].l, cons[i].r) == 1) changed = true;
      if (cons[i].kind == 0 && con_le(cons[i].r, cons[i].l) == 1) changed = true;
    }
    for (int u = 0; u < nunk && !cyc; u++) for (int j = 0; j < sol[u].n; j++) if (sol[u].v[j].k > rl_bound) { cyc = true; break; }
  }
  free(solLevel); solLevel = xmalloc((nunk ? nunk : 1) * sizeof(Level *));
  for (int u = 0; u < nunk; u++) solLevel[u] = nf_level(&sol[u]);
  im_clear(&applyMemo);
  return cyc;
}
static int rl_check(Str *report, bool cyc);
/* a unit in parts: constraints that share no unknown are solved apart, so that one declaration of a
   unit (an instance of an inductive type, a declaration that waited for it) does not fail the others.
   A part that fails is reported once per declaration it has constraints of; its unknowns become zero. */
static int *ufPar = NULL;
static int ufFind(int x) { while (ufPar[x] != x) { ufPar[x] = ufPar[ufPar[x]]; x = ufPar[x]; } return x; }
void rl_unseed(void) {
  free(seedOf); seedOf = NULL; nseedOf = 0;
  for (int u = 0; u < nunk; u++) sol[u].n = 0;
}
/* do l and r differ in exactly one place, a current unknown on both sides? 1: equal, 2: that, 0: otherwise */
static int soleDiff(Level *l, Level *r, int *ua, int *ub) {
  if (l == r) return 1;
  if (l->kind != r->kind) return 0;
  switch (l->kind) {
    case L_SUCC: return soleDiff(l->a, r->a, ua, ub);
    case L_MAX: case L_IMAX: {
      int x = soleDiff(l->a, r->a, ua, ub); if (!x) return 0;
      int y = soleDiff(l->b, r->b, ua, ub); if (!y) return 0;
      return x == 2 && y == 2 ? 0 : x == 2 || y == 2 ? 2 : 1;
    }
    case L_PARAM: { int a = unkOf(l->p), b = unkOf(r->p); if (a < 0 || b < 0) return 0; *ua = a; *ub = b; return 2; }
    default: return 0;
  }
}
static uint8_t *bndMark = NULL;
static bool anyFree(Level *h) {
  if (!h->hu || seenAt(h, 0)) return false;
  switch (h->kind) {
    case L_SUCC: return anyFree(h->a);
    case L_MAX: case L_IMAX: return anyFree(h->a) || anyFree(h->b);
    case L_PARAM: { int u = unkOf(h->p); return u >= 0 && !bndMark[ufFind(u)]; }
    default: return false;
  }
}
static bool bndChanged;
static void bndAll(Level *h) {
  if (!h->hu || seenAt(h, 0)) return;
  switch (h->kind) {
    case L_SUCC: bndAll(h->a); return;
    case L_MAX: case L_IMAX: bndAll(h->a); bndAll(h->b); return;
    case L_PARAM: { int u = unkOf(h->p); if (u >= 0 && !bndMark[ufFind(u)]) { bndMark[ufFind(u)] = 1; bndChanged = true; } return; }
    default: return;
  }
}
/* seeds for the unknowns tu[0..ntu) of the types of a unit's declarations; grp[k] is the Lean level of the
   sort that tu[k] is of, NULL for the argument of another constant's seed parameter.  Unknowns that an
   equation identifies share a seed; an unknown that some constraint bounds from above (its other side has
   no unknown left to raise) gets none; neither does the first sort of each Lean level with a parameter,
   whose height is that of the parameter.  The seeds, new level parameters, are put in out. */
/* key[k] >= 0: the unknowns with this key share one seed (those that nothing bounds); stored[k]: the level of a stored type,
   its seed is named from $1000 on.  Both may be NULL. */
int rl_seedCut = 0;
int rl_seed(const int *tu, Level **grp, int ntu, int *out, int max, const int *key, const uint8_t *stored) {
  rl_seedCut = 0;
  if (nunk == 0 || ntu == 0) return 0;
  ufPar = xmalloc((nunk + 1) * sizeof(int)); for (int u = 0; u < nunk; u++) ufPar[u] = u;
  for (long i = 0; i < ncons; i++) if (cons[i].kind == 0) {
    int a = -1, b = -1;
    if (soleDiff(cons[i].l, cons[i].r, &a, &b) == 2) { a = ufFind(a); b = ufFind(b); if (a != b) ufPar[b] = a; }
  }
  bndMark = xmalloc(nunk + 1); memset(bndMark, 0, nunk + 1);
  do {
    bndChanged = false;
    for (long i = 0; i < ncons; i++) {
      newWalk(); if (!anyFree(cons[i].r)) { newWalk(); bndAll(cons[i].l); }
      newWalk(); if (cons[i].kind == 0 && !anyFree(cons[i].l)) { newWalk(); bndAll(cons[i].r); }
    }
  } while (bndChanged);
  if (key) for (int k = 0; k < ntu; k++) if (key[k] >= 0 && !bndMark[ufFind(tu[k])])
    for (int j = 0; j < k; j++) if (key[j] == key[k] && !bndMark[ufFind(tu[j])]) { int a = ufFind(tu[j]), b = ufFind(tu[k]); if (a != b) ufPar[b] = a; break; }
  free(seedOf); seedOf = xmalloc((nunk + 1) * sizeof(int)); nseedOf = nunk;
  for (int u = 0; u < nunk; u++) seedOf[u] = -1;
  free(seedUp); seedUp = xcalloc(nunk + 1, 1);
  int n = 0;
  int *firstOf = xmalloc((ntu + 1) * sizeof(int));   /* per k: the class that stands for its Lean level, if k is the first of it */
  for (int k = 0; k < ntu; k++) {
    int c = ufFind(tu[k]);
    firstOf[k] = -1;
    if (bndMark[c] || seedOf[c] != -1) continue;
    if (grp[k] && grp[k]->hp) {
      int f = -1; bool isFirst = true;
      for (int j = 0; j < k; j++) if (grp[j] == grp[k] && firstOf[j] >= 0) { f = firstOf[j]; isFirst = false; break; }
      if (isFirst) { firstOf[k] = c; continue; }
      if (f == c) continue;
    }
    if (n >= max) { seedOf[c] = -3; rl_seedCut++; continue; }   /* over the limit: only counted */
    char nm[32]; bool st = false; if (stored) for (int j = 0; j < ntu && !st; j++) st = stored[j] && ufFind(tu[j]) == c;
    /* a number from 1000 on is a stored type's: the others have another name from there on */
    if (!st && n >= 1000) snprintf(nm, sizeof nm, "$a%d", n); else snprintf(nm, sizeof nm, "$%d", st ? 1000 + n : n);
    seedOf[c] = name_intern(nm); out[n++] = seedOf[c];
    seedUp[c] = grp[k] && grp[k]->kind == L_SUCC;   /* Type: Sort (s+1), what takes it as Type s gets the level s */
  }
  for (int u = 0; u < nunk; u++) if (seedOf[u] == -3) seedOf[u] = -1;
  for (int u = 0; u < nunk; u++) seedOf[u] = seedOf[ufFind(u)];
  for (int u = 0; u < nunk; u++) if (seedUp[ufFind(u)]) seedUp[u] = 1;
  free(firstOf); free(ufPar); ufPar = NULL; free(bndMark); bndMark = NULL;
  if (n == 0) { free(seedOf); seedOf = NULL; nseedOf = 0; }
  return n;
}
static void paramMask(Level *h, const int *seeds, int ns, SeedSet *out);
/* the seeds of a term of a normal form, added to out; true: there is one */
static bool seedsOf(LTerm x, const int *seeds, int ns, SeedSet *out) {
  if (x.p == -1) return false;
  SeedSet s = {{0}};
  if (x.p >= 0) { for (int k = 0; k < ns; k++) if (seeds[k] == x.p) { ss_add(&s, k); break; } }
  else { newWalk(); paramMask(atoms[-2 - x.p], seeds, ns, &s); }
  return ss_join(out, &s);
}
static int ss_first(const SeedSet *s, int ns) { for (int k = 0; k < ns; k++) if (ss_has(s, k)) return k; return -1; }
static bool storedName(int p) { return p >= 0 && atoi(name_str(p) + 1) >= 1000; }
static void seedDrop(int p, bool *touched, int k) {
  for (int u = 0; u < nseedOf; u++) if (seedOf[u] == p) { seedOf[u] = -1; seedUp[u] = 0; }
  touched[k] = true;
}
/* q becomes p + d; the name of a stored type's level stays */
static bool seedMerge(int p, int q, long d) {
  for (int u = 0; u < nseedOf; u++) if (seedOf[u] == q && seedUp[u] + d > 8) return false;
  int nm = storedName(q) && !storedName(p) ? q : p;
  for (int u = 0; u < nseedOf; u++) if (seedOf[u] == q) { seedOf[u] = -2; seedUp[u] += d; }
  for (int u = 0; u < nseedOf; u++) if (seedOf[u] == p || seedOf[u] == -2) seedOf[u] = nm;
  return true;
}
/* The constraints do not hold for all values of the seeds. Where one fails because a seed p + k is not below the other side:
   if another seed q + m is there, the two become one (the higher of the two is the lower one and a number); if none is, p is no
   seed any more, and its unknowns have their least solution. Several at once, as long as they concern different seeds. */
int rl_seedRepair(int *seeds, int ns) {
  bool dbg = getenv("MLCHECK_RL_POLYDEBUG") != NULL; bool touched[MAX_SEEDS] = {false}; bool any = false;
  for (int u = 0; u < nunk; u++) sol[u].n = 0;
  im_clear(&applyMemo);
  fixOrd = NULL;
  if (rl_fix()) {   /* a cycle: the seed that has grown most is in it */
    int b = -1; long bk = 8;
    for (int u = 0; u < nunk; u++) for (int j = 0; j < sol[u].n; j++) if (sol[u].v[j].k > bk) {
      SeedSet m = {{0}}; if (seedsOf(sol[u].v[j], seeds, ns, &m)) { bk = sol[u].v[j].k; b = ss_first(&m, ns); } }
    if (b < 0) return -1;
    if (dbg) printf("      [cycle] drop %s\n", name_str(seeds[b]));
    seedDrop(seeds[b], touched, b); any = true;
  } else for (long i = 0; i < ncons; i++) for (int side = 0; side < (cons[i].kind == 0 ? 2 : 1); side++) {
    Level *l = side ? cons[i].r : cons[i].l, *r = side ? cons[i].l : cons[i].r;
    NF a = {0}, b = {0}; nf_forget(); nf_eval(l, 0, &a); nf_eval(r, 0, &b);
    SeedSet rm = {{0}}; for (int j = 0; j < b.n; j++) seedsOf(b.v[j], seeds, ns, &rm);
    for (int j = 0; j < a.n; j++) if (!nf_dominated(&b, a.v[j])) {
      SeedSet lm = {{0}}; if (!seedsOf(a.v[j], seeds, ns, &lm)) continue;
      bool busy = false; for (int k = 0; k < ns; k++) if (touched[k] && (ss_has(&lm, k) || ss_has(&rm, k))) busy = true;
      if (busy) continue;
      int p = ss_first(&lm, ns), q = -1;
      for (int k = 0; k < ns; k++) if (ss_has(&rm, k) && !ss_has(&lm, k) && (q < 0 || (storedName(seeds[k]) == storedName(seeds[p]) && storedName(seeds[q]) != storedName(seeds[p])))) q = k;   /* a stored type's level with another such, if there is one */
      bool done = false;
      if (q >= 0) {
        long d = 0;
        if (a.v[j].p >= 0) for (int e = 0; e < b.n; e++) if (b.v[e].p == seeds[q]) d = a.v[j].k - b.v[e].k;
        if (d < 0 && cons[i].kind != 0) d = 0;
        done = d >= 0 ? seedMerge(seeds[p], seeds[q], d) : seedMerge(seeds[q], seeds[p], -d);
        if (done) { touched[p] = touched[q] = true; if (dbg) printf("      [merge] %s %s %+ld @ %s\n", name_str(seeds[p]), name_str(seeds[q]), d, cons[i].site >= 0 ? name_str(cons[i].site) : "-"); }
      }
      if (!done) { if (dbg) printf("      [drop] %s @ %s\n", name_str(seeds[p]), cons[i].site >= 0 ? name_str(cons[i].site) : "-"); seedDrop(seeds[p], touched, p); }
      any = true;
    }
    free(a.v); free(b.v);
  }
  for (int u = 0; u < nunk; u++) sol[u].n = 0;
  im_clear(&applyMemo); nf_forget();
  if (!any) return -1;
  int n = 0;
  for (int k = 0; k < ns; k++) { bool in = false; for (int u = 0; u < nseedOf && !in; u++) in = seedOf[u] == seeds[k]; if (in) seeds[n++] = seeds[k]; }
  return n;
}
int rl_seedName(int u) { return seedOf && u < nseedOf ? seedOf[u] : -1; }
/* the slower way, that needs no reason why they do not fit: the seeds that are kept grow by halves of the rest; one that does not
   fit is merged with a kept one if that fits, else dropped. The stored types' levels come first. */
static int *svOf = NULL; static uint8_t *svUp = NULL;
void rl_seedSave(void) {
  svOf = xrealloc(svOf, (nseedOf + 1) * sizeof(int)); svUp = xrealloc(svUp, nseedOf + 1);
  if (nseedOf) { memcpy(svOf, seedOf, nseedOf * sizeof(int)); memcpy(svUp, seedUp, nseedOf); }
}
static int keepTo[MAX_SEEDS]; static int keepTries; static double keepT0;   /* per seed: -1 dropped, else the seed that it is */
static bool keepTry(const int *seeds, int ns, bool (*fits)(void)) {
  keepTries++;
  for (int u = 0; u < nseedOf; u++) {
    seedOf[u] = -1; seedUp[u] = 0;
    if (svOf[u] >= 0) for (int k = 0; k < ns; k++) if (seeds[k] == svOf[u]) { if (keepTo[k] >= 0) { seedOf[u] = seeds[keepTo[k]]; seedUp[u] = svUp[u]; } break; }
  }
  for (int u = 0; u < nunk; u++) sol[u].n = 0;
  im_clear(&applyMemo); nf_forget();
  return fits();
}
static void keepAdd(const int *seeds, int ns, const int *ord, int lo, int hi, bool (*fits)(void)) {
  if (lo >= hi || now_sec() - keepT0 > 10) return;   /* no more time for it: the rest is dropped */
  for (int i = lo; i < hi; i++) keepTo[ord[i]] = ord[i];
  if (keepTry(seeds, ns, fits)) return;
  for (int i = lo; i < hi; i++) keepTo[ord[i]] = -1;
  if (hi - lo > 1) { int m = (lo + hi) / 2; keepAdd(seeds, ns, ord, lo, m, fits); keepAdd(seeds, ns, ord, m, hi, fits); return; }
  int x = ord[lo], tried = 0;
  for (int i = 0; i < lo && tried < 6 && now_sec() - keepT0 < 10; i++) { int y = ord[i]; if (keepTo[y] != y || storedName(seeds[y]) != storedName(seeds[x])) continue;
    tried++; keepTo[x] = y; if (keepTry(seeds, ns, fits)) return; }
  keepTo[x] = -1;
}
int rl_seedKeep(int *seeds, int ns, bool (*fits)(void)) {
  bool dbg = getenv("MLCHECK_RL_POLYDEBUG") != NULL; int ord[MAX_SEEDS], n = 0;
  if (nseedOf == 0) return -1;
  for (int s = 1; s >= 0; s--) for (int k = 0; k < ns; k++) if (storedName(seeds[k]) == (s == 1)) ord[n++] = k;
  for (int k = 0; k < ns; k++) keepTo[k] = -1;
  keepTries = 0; keepT0 = now_sec();
  if (!keepTry(seeds, ns, fits)) return -1;
  keepAdd(seeds, ns, ord, 0, ns, fits);
  if (!keepTry(seeds, ns, fits)) return -1;   /* the last try may have been one that did not fit */
  if (dbg) for (int k = 0; k < ns; k++) if (keepTo[k] != k) printf("      [keep] %s %s\n", name_str(seeds[k]), keepTo[k] < 0 ? "dropped" : name_str(seeds[keepTo[k]]));
  if (dbg) printf("      [keep] %d tries\n", keepTries);
  n = 0; for (int k = 0; k < ns; k++) if (keepTo[k] == k) seeds[n++] = seeds[k];
  return n;
}
bool rl_seeded(int u) { return seedOf && u < nseedOf && seedOf[u] >= 0; }
static void paramMask(Level *h, const int *seeds, int ns, SeedSet *out) {
  if (!h->hp || seenAt(h, 0)) return;
  switch (h->kind) {
    case L_SUCC: paramMask(h->a, seeds, ns, out); return;
    case L_MAX: case L_IMAX: case L_DUAL: paramMask(h->a, seeds, ns, out); paramMask(h->b, seeds, ns, out); return;
    case L_PARAM: for (int k = 0; k < ns; k++) if (seeds[k] == h->p) { ss_add(out, k); return; } return;
    default: return;
  }
}
/* which of the seeds the solution of unknown u mentions, added to out */
void rl_seedMask(int u, const int *seeds, int ns, SeedSet *out) {
  for (int j = 0; j < sol[u].n; j++) {
    int p = sol[u].v[j].p;
    if (p >= 0) { for (int k = 0; k < ns; k++) if (seeds[k] == p) ss_add(out, k); }
    else if (p <= -2) newWalk(), paramMask(atoms[-2 - p], seeds, ns, out);
  }
}
Level *rl_fresh(void) { return lv_dual(lv_zero, newUnknown()); }   /* no Lean level: a seed only occurs in heights */
/* the current unknowns of a level (either part), each given to f */
static void unknowns_go(Level *h, void (*f)(int u));
void lv_unknowns(Level *h, void (*f)(int u)) { newWalk(); unknowns_go(h, f); }
static void unknowns_go(Level *h, void (*f)(int u)) {
  if (!h->hu || seenAt(h, 0)) return;
  switch (h->kind) {
    case L_SUCC: unknowns_go(h->a, f); return;
    case L_MAX: case L_IMAX: case L_DUAL: unknowns_go(h->a, f); unknowns_go(h->b, f); return;
    case L_PARAM: { int u = unkOf(h->p); if (u >= 0) f(u); return; }
    default: return;
  }
}
static void conUnks(Level *h, int *first) {
  if (!h->hu || seenAt(h, 0)) return;
  switch (h->kind) {
    case L_SUCC: conUnks(h->a, first); return;
    case L_MAX: case L_IMAX: conUnks(h->a, first); conUnks(h->b, first); return;
    case L_PARAM: { int u = unkOf(h->p); if (u < 0) return; if (*first < 0) *first = ufFind(u); else { int a = ufFind(*first), b = ufFind(u); if (a != b) ufPar[b] = a; *first = a; } return; }
    default: return;
  }
}
static long *partKey = NULL;
static int partCmp(const void *x, const void *y) {
  long a = *(const long *)x, b = *(const long *)y;
  return partKey[a] < partKey[b] ? -1 : partKey[a] > partKey[b] ? 1 : a < b ? -1 : a > b ? 1 : 0;
}
long rlGuideTried = 0, rlGuideRun = 0;
int rl_solve_parts(void (*bad)(int owner, const char *msg)) {
  int nbad = 0;
  ufPar = xmalloc((nunk + 1) * sizeof(int)); for (int u = 0; u < nunk; u++) ufPar[u] = u;
  int *firstOf = xmalloc((ncons + 1) * sizeof(int));
  for (long i = 0; i < ncons; i++) { int f = -1; newWalk(); conUnks(cons[i].l, &f); newWalk(); conUnks(cons[i].r, &f); firstOf[i] = f; }
  partKey = xmalloc((ncons + 1) * sizeof(long)); long *ord = xmalloc((ncons + 1) * sizeof(long));
  for (long i = 0; i < ncons; i++) { partKey[i] = firstOf[i] < 0 ? (long)nunk + i : ufFind(firstOf[i]); ord[i] = i; }
  qsort(ord, ncons, sizeof(long), partCmp);
  fixOrd = ord;
  for (long lo = 0; lo < ncons; ) {
    long hi = lo; while (hi < ncons && partKey[ord[hi]] == partKey[ord[lo]]) hi++;
    fixLo = lo; fixHi = hi;
    bool cyc = rl_fix();
    static int guide = -1; if (guide < 0) { const char *e = getenv("MLCHECK_RL_GUIDE"); guide = e ? atoi(e) : 1; }
    if (guide) {
      bool bad0 = cyc;
      if (!bad0) {
        bool saved = rl_on; rl_on = false;
        for (long q = lo; q < hi && !bad0; q++) {
          long i = ord[q];
          Level *l = apply_h(cons[i].l), *r = apply_h(cons[i].r);
          if (!(cons[i].kind == 0 ? (l == r || (lv_leq(l, r) && lv_leq(r, l))) : lv_leq(l, r))) bad0 = true;
        }
        rl_on = saved;
      }
      if (bad0) {
        rlGuideTried++;
        /* small caps first: the guide is the greatest solution under the cap, and what the iteration takes from it
           can be as high */
        static const long caps[] = {2, 3, 4, 6, 9, 14, 24};
        for (int q0 = 0; q0 < 7; q0++) {
          g_cap = caps[q0];
          if (!g_compute(lo, hi, ord)) continue;
          long key = partKey[ord[lo]];
          for (int u = 0; u < nunk; u++) if (ufFind(u) == key) { sol[u].n = 0; solLevel[u] = lv_zero; }
          im_clear(&applyMemo);
          gOn = true; cyc = rl_fix(); gOn = false;
          bool ok = !cyc;
          bool saved = rl_on; rl_on = false;
          for (long q = lo; q < hi && ok; q++) {
            long i = ord[q];
            Level *l = apply_h(cons[i].l), *r = apply_h(cons[i].r);
            ok = cons[i].kind == 0 ? (l == r || (lv_leq(l, r) && lv_leq(r, l))) : lv_leq(l, r);
          }
          rl_on = saved;
          if (ok) { rlGuideRun++; break; }
        }
      }
    }
    Str rep; str_init(&rep);
    bool failed = false;
    if (cyc) {
      long key = partKey[ord[lo]];
      { const char *e = getenv("MLCHECK_RL_BLAME"); if (e && (strcmp(e, "all") == 0 || (cons[ord[lo]].owner >= 0 && strcmp(e, name_str(cons[ord[lo]].owner)) == 0))) rl_blame(); }
      for (int u = 0; u < nunk; u++) if (ufFind(u) == key) { if (!rl_failkeep()) { sol[u].n = 0; solLevel[u] = lv_zero; } }
      im_clear(&applyMemo);
      failed = true; str_add(&rep, " heights grow without bound; [");
      lv_toString(&rep, cons[ord[lo]].l); str_add(&rep, cons[ord[lo]].kind == 0 ? " = " : " <= "); lv_toString(&rep, cons[ord[lo]].r); str_add(&rep, "]");
    } else {
      bool saved = rl_on; rl_on = false;
      for (long q = lo; q < hi && !failed; q++) {
        long i = ord[q];
        Level *l = apply_h(cons[i].l), *r = apply_h(cons[i].r);
        bool ok = cons[i].kind == 0 ? (l == r || (lv_leq(l, r) && lv_leq(r, l))) : lv_leq(l, r);
        if (!ok) {
          failed = true;
          str_add(&rep, " ["); lv_toString(&rep, cons[i].l); str_add(&rep, cons[i].kind == 0 ? " = " : " <= "); lv_toString(&rep, cons[i].r);
          str_add(&rep, "  i.e. "); lv_toString(&rep, l); str_add(&rep, cons[i].kind == 0 ? " = " : " <= "); lv_toString(&rep, r); str_add(&rep, "]");
        }
      }
      rl_on = saved;
    }
    if (failed) {
      nbad++;
      for (long q = lo; q < hi; q++) {
        bool seen = false;
        for (long p = lo; p < q && !seen; p++) if (cons[ord[p]].owner == cons[ord[q]].owner) seen = true;
        if (!seen) bad(cons[ord[q]].owner, rep.s ? rep.s : "");
      }
    }
    str_free(&rep);
    lo = hi;
  }
  fixOrd = NULL;
  if (ncons == 0) rl_fix();
  for (int u = 0; u < nunk; u++) solLevel[u] = nf_level(&sol[u]);
  im_clear(&applyMemo);
  free(ufPar); ufPar = NULL; free(firstOf); free(partKey); partKey = NULL; free(ord);
  return nbad;
}
int rl_solve(Str *report) {
  bool cyc = rl_fix();
  static int guide = -1; if (guide < 0) { const char *e = getenv("MLCHECK_RL_GUIDE"); guide = e ? atoi(e) : 1; }
  if (!guide) return rl_check(report, cyc);
  if (!cyc && rl_check(NULL, false) == 0) return rl_check(report, false);
  rlGuideTried++;
  long *ord = xmalloc((ncons + 1) * sizeof(long)); for (long i = 0; i < ncons; i++) ord[i] = i;
  static const long caps[] = {2, 3, 4, 6, 9, 14, 24};
  for (int q = 0; q < 7; q++) {
    g_cap = caps[q];
    if (!g_compute(0, ncons, ord)) continue;
    for (int u = 0; u < nunk; u++) sol[u].n = 0;
    im_clear(&applyMemo);
    gOn = true; cyc = rl_fix(); gOn = false; rlGuideRun++;
    if (!cyc && rl_check(NULL, false) == 0) break;
  }
  free(ord);
  return rl_check(report, cyc);
}
/* the solution of the first m constraints alone (a theorem's statement, when its proof fails) */
int rl_solve_prefix(long m, Str *report) {
  if (m < ncons) ncons = m;
  for (int u = 0; u < nunk; u++) sol[u].n = 0;
  return rl_check(report, rl_fix());
}
static int rl_check(Str *report, bool cyc) {
  int bad = 0;
  if (cyc) {
    if (rl_wantBlame) rl_blame();
    /* no exact check: the partial solution is not one, and it can be huge */
    if (report) {
      str_add(report, " heights grow without bound;");
      for (long i = 0; i < ncons && i < 2; i++) { str_add(report, " ["); lv_toString(report, cons[i].l); str_add(report, cons[i].kind == 0 ? " = " : " <= "); lv_toString(report, cons[i].r); str_add(report, "]"); }
    }
    /* the declarations of a failed unit keep their Lean levels: every unknown is zero */
    for (int u = 0; u < nunk; u++) { if (rl_failkeep()) solLevel[u] = nf_level(&sol[u]); else { sol[u].n = 0; solLevel[u] = lv_zero; } }
    im_clear(&applyMemo);
    return 1;
  }
  /* the exact check of every constraint under the solution */
  bool saved = rl_on; rl_on = false;
  for (long i = 0; i < ncons; i++) {
    Level *l = apply_h(cons[i].l), *r = apply_h(cons[i].r);
    bool ok = cons[i].kind == 0 ? (l == r || (lv_leq(l, r) && lv_leq(r, l))) : lv_leq(l, r);
    if (!ok) {
      bad++;
      if (rl_wantBlame && bad <= 2) {
        printf("      fails @ %s in %s\n", cons[i].site >= 0 ? name_str(cons[i].site) : "-", cons[i].owner >= 0 ? name_str(cons[i].owner) : "-");
        int bu = -1; long bkk = -1; newWalk(); maxUnk(cons[i].l, &bu, &bkk); newWalk(); maxUnk(cons[i].r, &bu, &bkk); if (bu >= 0) rl_blameFrom(bu);
      }
      if (report && bad <= 3) {
        str_add(report, " ["); lv_toString(report, cons[i].l); str_add(report, cons[i].kind == 0 ? " = " : " <= ");
        lv_toString(report, cons[i].r);
        if (!cyc) { str_add(report, "  i.e. "); lv_toString(report, l); str_add(report, cons[i].kind == 0 ? " = " : " <= "); lv_toString(report, r); }
        str_add(report, "]");
      }
    }
  }
  rl_on = saved;
  return bad;
}

/* MLCHECK_RL_UNSATCORE: when a declaration does not fit even with every free level dropped, a smallest
   (irredundant) set of its constraints that still have no common solution, each with the declaration it
   comes from. Off by default. Deletion-based: a constraint is dropped when the rest are still unsolvable,
   so what is left is a minimal clash -- every one of it is needed for the contradiction.
   coreFits compacts the active constraints to the front of a copy and asks rl_solve, so the verdict is
   exactly the solver's own (the guided search included), not a weaker check. */
static Con *coreSave = NULL;
static bool coreFits(const uint8_t *active) {
  long n = 0;
  for (long i = 0; i < ncons; i++) if (active[i]) coreSave[n++] = cons[i];
  Con *keep = cons; long nkeep = ncons;
  cons = coreSave; ncons = n;
  for (int u = 0; u < nunk; u++) sol[u].n = 0;
  int bad = rl_solve(NULL);
  cons = keep; ncons = nkeep;
  return bad == 0;
}
void rl_core(const char *who) {
  if (ncons <= 0) { printf("      (no constraints)\n"); return; }
  uint8_t *active = xmalloc(ncons);
  memset(active, 1, ncons);
  coreSave = xmalloc(ncons * sizeof(Con));
  if (coreFits(active)) { printf("      (no clash: the constraints do fit together)\n"); free(active); free(coreSave); coreSave = NULL; fflush(stdout); return; }
  double t0 = now_sec(); const char *bs = getenv("MLCHECK_RL_CORESECS"); double budget = bs ? atof(bs) : 60.0;
  bool full = true;
  for (long i = 0; i < ncons; i++) {
    if (!active[i]) continue;
    if (now_sec() - t0 > budget) { full = false; break; }
    active[i] = 0;
    if (coreFits(active)) active[i] = 1;   /* needed for the clash: keep it */
  }
  long m = 0; for (long i = 0; i < ncons; i++) if (active[i]) m++;
  printf("      %s set of %ld clashing constraints of %s%s:\n", full ? "smallest" : "a", m, who, full ? "" : " (time limit; not fully reduced)");
  (void)coreFits(active);   /* leave solLevel at the core's own least solution, for the i.e. forms */
  bool saved = rl_on; rl_on = false;
  for (long i = 0; i < ncons; i++) if (active[i]) {
    Level *l = apply_h(cons[i].l), *r = apply_h(cons[i].r);
    bool ok = cons[i].kind == 0 ? (l == r || (lv_leq(l, r) && lv_leq(r, l))) : lv_leq(l, r);
    Str b; str_init(&b);
    lv_toString(&b, cons[i].l); str_add(&b, cons[i].kind == 0 ? "  =  " : "  <=  "); lv_toString(&b, cons[i].r);
    str_add(&b, "   i.e. "); lv_toString(&b, l); str_add(&b, cons[i].kind == 0 ? "  =  " : "  <=  "); lv_toString(&b, r);
    printf("        %s%s      @ %s  in %s\n", ok ? "" : "clashes: ", b.s,
      cons[i].site >= 0 ? name_str(cons[i].site) : "-", cons[i].owner >= 0 ? name_str(cons[i].owner) : "-");
    str_free(&b);
  }
  rl_on = saved; im_clear(&applyMemo);
  free(active); free(coreSave); coreSave = NULL; fflush(stdout);
}

/* The heights of a unit (since rl_begin) have the time of one declaration (MLCHECK_DECL_SECONDS, or MLCHECK_RL_SECONDS) together: rl_late is set when it is over. The declaration
   that is checked at the moment, if any, does not lose what they take. Then every unknown is zero, as for heights that do not fit. */
static bool inTime(int (*f)(void *), void *x, int *res) {
  Handler h; double t0 = now_sec(), end = g_deadline; bool had = g_has_deadline, on = rl_on;
  if (rlLeft <= 0) rl_late = true;
  if (rl_late) return false;
  g_deadline = t0 + rlLeft; g_has_deadline = true;
  if (TRY(h)) { *res = f(x); try_pop(&h); }
  else {
    if (g_ex != EX_TIMEOUT) { g_deadline = end; g_has_deadline = had; rethrow(); }
    rl_late = true; rl_on = on; gOn = false; fixOrd = NULL; free(ufPar); ufPar = NULL; free(partKey); partKey = NULL;
  }
  double dt = now_sec() - t0;
  g_deadline = end + dt; g_has_deadline = had; rlLeft -= dt;
  return !rl_late;
}
typedef struct { Str *report; long m; void (*bad)(int, const char *); } HeightJob;
static int job_all(void *x) { return rl_solve(((HeightJob *)x)->report); }
static int job_prefix(void *x) { return rl_solve_prefix(((HeightJob *)x)->m, ((HeightJob *)x)->report); }
static int job_parts(void *x) { return rl_solve_parts(((HeightJob *)x)->bad); }
/* rl_solve_parts if bad is given, rl_solve_prefix if m >= 0, else rl_solve, in the time that is left */
int rl_solve_timed(void (*bad)(int owner, const char *msg), long m, Str *report) {
  HeightJob j = { report, m, bad }; int res = 0;
  if (inTime(bad ? job_parts : m >= 0 ? job_prefix : job_all, &j, &res)) return res;
  char msg[80]; snprintf(msg, sizeof msg, " not solved in %g s", rl_seconds());
  solLevel = xrealloc(solLevel, (nunk ? nunk : 1) * sizeof(Level *));
  for (int u = 0; u < nunk; u++) { if (rl_failkeep()) solLevel[u] = nf_level(&sol[u]); else { sol[u].n = 0; solLevel[u] = lv_zero; } }
  im_clear(&applyMemo);
  if (report) str_add(report, msg);
  if (bad) for (long i = 0; i < ncons; i++) { bool seen = false; for (long k = 0; k < i && !seen; k++) seen = cons[k].owner == cons[i].owner; if (!seen) bad(cons[i].owner, msg); }
  return 1;
}

/* widening: the unknown of a binder sort Type l (height imax(?x, l+1)), -1 if none */
int rl_binder_unknown(Level *l) {
  if (l->kind != L_DUAL) return -1;
  Level *h = l->b;
  if ((h->kind != L_IMAX && h->kind != L_MAX) || h->a->kind != L_PARAM || h->b->kind != L_SUCC) return -1;
  return unkOf(h->a->p);
}
static void unk_in(Level *h, uint8_t *mark) {
  if (!h->hu || seenAt(h, 0)) return;
  switch (h->kind) {
    case L_SUCC: unk_in(h->a, mark); return;
    case L_MAX: case L_IMAX: unk_in(h->a, mark); unk_in(h->b, mark); return;
    case L_PARAM: { int u = unkOf(h->p); if (u >= 0) mark[u] = 1; return; }
    default: return;
  }
}
void rl_mark_unknowns(Level *l, uint8_t *mark) { if (l->kind == L_DUAL) { newWalk(); unk_in(l->b, mark); } }
Level *rl_solved(Level *l) {
  if (l->kind != L_DUAL) return l;
  if (!solLevel) return l->b;
  return apply_h(l->b);
}
/* a level in a simpler equal form (certificates): max and imax with a part that is zero, equal to
   or below the other; imax with a successor as second part is max */
static bool leq_plain(Level *a, Level *b) { bool s = rl_on; rl_on = false; bool r = lv_leq(a, b); rl_on = s; return r; }
static bool simp_pos(Level *l) { return isNZ(l); }   /* surely not zero */
static Level *lv_simp1(Level *l);
Level *lv_simp(Level *l) {
  static IMap big; static bool init = false; uint64_t v;
  if (l->size <= LV_BIG) return lv_simp1(l);
  if (!init) { im_init(&big, 256); init = true; }
  if (im_find(&big, (uint64_t)l->id, &v)) return (Level *)(uintptr_t)v;
  Level *r = lv_simp1(l); im_insert(&big, (uint64_t)l->id, (uint64_t)(uintptr_t)r); return r;
}
static Level *lv_simp1(Level *l) {
  switch (l->kind) {
    case L_SUCC: return lv_mk(L_SUCC, lv_simp(l->a), NULL, 0);
    case L_MAX: case L_IMAX: {
      Level *a = lv_simp(l->a), *b = lv_simp(l->b);
      if (lv_isZero(b)) return l->kind == L_IMAX ? lv_zero : a;
      if (lv_isZero(a) || a == b) return b;
      if (l->kind == L_IMAX && b->kind == L_IMAX) {
        /* imax a (imax y v) = imax (max a y) v, and under imax _ v an imax x v is max x v */
        Level *a1 = (a->kind == L_IMAX && a->b == b->b) ? a->a : a;
        return lv_simp(lv_mk(L_IMAX, lv_mk(L_MAX, a1, b->a, 0), b->b, 0));
      }
      if (l->kind == L_IMAX && !simp_pos(b)) return lv_mk(L_IMAX, a, b, 0);
      leqLeft = 1 << 16; bool ab = leq_plain(a, b); leqLeft = 1 << 16; bool ba = !ab && leq_plain(b, a); leqLeft = -1;   /* steps, not time: the same in every run */
      if (ab) return b;
      if (ba) return a;
      return lv_mk(L_MAX, a, b, 0);
    }
    default: return l;
  }
}
static bool nf_same(const NF *a, const NF *b) {
  for (int i = 0; i < a->n; i++) if (!nf_dominated(b, a->v[i])) return false;
  for (int i = 0; i < b->n; i++) if (!nf_dominated(a, b->v[i])) return false;
  return true;
}
/* raises unknown x to at least the solved height c, if the constraints then still have a solution
   in which the marked unknowns (other than x) keep their values */
/* the unknown of a level argument of a type-like parameter (height max(?y, l), or ?y), -1 if none */
int rl_arg_unknown(Level *l) {
  if (l->kind != L_DUAL) return -1;
  Level *h = l->b;
  if (h->kind == L_PARAM) return unkOf(h->p);
  if (h->kind == L_MAX && h->a->kind == L_PARAM) return unkOf(h->a->p);
  return -1;
}
static int job_fits(void *why) { return rl_fix() ? 1 : rl_check(why, false) ? 2 : 0; }
bool rl_try_raise(int x, Level *c, const uint8_t *keep, bool pred) {
  NF cn = {0}; nf_forget(); nf_eval(c, 0, &cn);
  if (pred) for (int i = 0; i < cn.n; i++) { if (cn.v[i].k < 1) { free(cn.v); return false; } cn.v[i].k--; }
  bool need = false;
  for (int i = 0; i < cn.n; i++) if (!nf_dominated(&sol[x], cn.v[i])) need = true;
  if (!need) { free(cn.v); return false; }
  NF *save = xmalloc((nunk ? nunk : 1) * sizeof(NF));
  for (int u = 0; u < nunk; u++) {
    save[u].n = save[u].cap = sol[u].n; save[u].v = NULL;
    if (sol[u].n) { save[u].v = xmalloc(sol[u].n * sizeof(LTerm)); memcpy(save[u].v, sol[u].v, sol[u].n * sizeof(LTerm)); }
  }
  for (int i = 0; i < cn.n; i++) if (cn.v[i].p != -1 || cn.v[i].k > 0) nf_add(&sol[x], cn.v[i].p, cn.v[i].k);
  free(cn.v);
  static int wd = -1; if (wd < 0) wd = getenv("MLCHECK_RL_WDEBUG") ? 1 : 0;
  Str why; str_init(&why); int fits = 1; bool late = !inTime(job_fits, wd ? &why : NULL, &fits), ok = !late && fits == 0;
  if (!ok && wd) printf(late ? "        no time left\n" : fits == 1 ? "        grows without bound\n" : "        because%s\n", why.s ? why.s : "");
  str_free(&why);
  if (ok && wd) for (int u = 0; u < nunk; u++) if (u != x && keep[u] && !nf_same(&save[u], &sol[u])) printf("        a kept level %d moves\n", u);
  if (ok) for (int u = 0; u < nunk && ok; u++) if (u != x && keep[u] && !nf_same(&save[u], &sol[u])) ok = false;
  if (ok) { for (int u = 0; u < nunk; u++) free(save[u].v); free(save); return true; }
  for (int u = 0; u < nunk; u++) { free(sol[u].v); sol[u] = save[u]; }
  free(save);
  free(solLevel); solLevel = xmalloc((nunk ? nunk : 1) * sizeof(Level *));
  for (int u = 0; u < nunk; u++) solLevel[u] = nf_level(&sol[u]);
  im_clear(&applyMemo);
  return false;
}
/* the same for several unknowns together, none of the others kept */
bool rl_try_raise_set(const int *xs, int n, Level *c) {
  NF cn = {0}; nf_forget(); nf_eval(c, 0, &cn);
  NF *save = xmalloc((nunk ? nunk : 1) * sizeof(NF));
  for (int u = 0; u < nunk; u++) {
    save[u].n = save[u].cap = sol[u].n; save[u].v = NULL;
    if (sol[u].n) { save[u].v = xmalloc(sol[u].n * sizeof(LTerm)); memcpy(save[u].v, sol[u].v, sol[u].n * sizeof(LTerm)); }
  }
  for (int k = 0; k < n; k++) for (int i = 0; i < cn.n; i++) if (cn.v[i].p != -1 || cn.v[i].k > 0) nf_add(&sol[xs[k]], cn.v[i].p, cn.v[i].k);
  free(cn.v);
  int fits = 1; bool ok = inTime(job_fits, NULL, &fits) && fits == 0;
  if (ok) { for (int u = 0; u < nunk; u++) free(save[u].v); free(save); return true; }
  for (int u = 0; u < nunk; u++) { free(sol[u].v); sol[u] = save[u]; }
  free(save);
  free(solLevel); solLevel = xmalloc((nunk ? nunk : 1) * sizeof(Level *));
  for (int u = 0; u < nunk; u++) solLevel[u] = nf_level(&sol[u]);
  im_clear(&applyMemo);
  return false;
}
