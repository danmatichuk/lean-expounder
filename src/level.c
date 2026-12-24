/* Universe levels, hash-consed, with the complete decision procedure for <= (level.sml). */
#include "expounder.h"

Level *lv_zero;
LevelList *ll_empty;
/* the tables: the main thread's, which a worker reads (the environment is not changed while
   workers run), and a worker's own for the levels and lists the main thread's lacks */
typedef struct { Level **a; uint32_t cap, used; } LTab;
typedef struct { LevelList **a; uint32_t cap, used; } LLTab;
static LTab ltS; static TLS LTab ltW;
static LLTab lltS; static TLS LLTab lltW;
static int lcounter = 0;
static TLS IMap eqCache;

static uint32_t lhash(int kind, Level *a, Level *b, int p) {
  uint64_t h = (uint64_t)kind * 0x9E3779B97F4A7C15ULL;
  h = mix64(h ^ (uint64_t)(a ? a->id + 1 : 0));
  h = mix64(h ^ ((uint64_t)(b ? b->id + 1 : 0) << 1));
  h = mix64(h ^ (uint64_t)(uint32_t)p);
  return (uint32_t)h;
}
static uint32_t lhashL(Level *l) { return lhash(l->kind, l->a, l->b, l->p); }

static Level *lt_find(const LTab *t, uint32_t h, int kind, Level *a, Level *b, int p, uint32_t *slot) {
  if (!t->cap) { if (slot) *slot = 0; return NULL; }
  uint32_t i = h & (t->cap - 1);
  for (;;) {
    Level *l = t->a[i];
    if (!l) { if (slot) *slot = i; return NULL; }
    if (l->kind == kind && l->a == a && l->b == b && l->p == p) return l;
    i = (i + 1) & (t->cap - 1);
  }
}
static void lt_grow(LTab *t) {
  if ((t->used + 1) * 2 <= t->cap) return;
  bool pz = t == &ltS && ov_pause();
  uint32_t oc = t->cap; Level **ot = t->a;
  t->cap = t->cap ? 2 * t->cap : 4096; t->a = xcalloc(t->cap, sizeof(Level *));
  for (uint32_t j = 0; j < oc; j++) if (ot[j]) {
    uint32_t i = lhashL(ot[j]) & (t->cap - 1);
    while (t->a[i]) i = (i + 1) & (t->cap - 1);
    t->a[i] = ot[j];
  }
  free(ot);
  ov_resume(pz);
}
Level *lv_mk(int kind, Level *a, Level *b, int p) {
  if (kind != L_PARAM) p = 0;
  uint32_t h = lhash(kind, a, b, p), i;
  Level *r;
  if (g_worker && (r = lt_find(&ltS, h, kind, a, b, p, NULL))) return r;
  LTab *t = g_worker ? &ltW : &ltS;
  lt_grow(t);
  if ((r = lt_find(t, h, kind, a, b, p, &i))) return r;
  Level *l = palloc(sizeof(Level));
  l->id = g_worker || g_overlap ? ATOMIC_ADD(lcounter, 1) : lcounter++; l->kind = kind; l->a = a; l->b = b; l->p = p;
  switch (kind) {
    case L_ZERO: l->hp = false; break;
    case L_SUCC: l->hp = a->hp; break;
    case L_MAX: case L_IMAX: l->hp = a->hp || b->hp; break;
    default: l->hp = true;
  }
  __atomic_store_n(&t->a[i], l, __ATOMIC_RELEASE); t->used++;
  return l;
}

/* interned lists of levels (the levels of a constant) */
static uint32_t llhash(Level **ls, int n) {
  uint64_t h = 0x12345 + n;
  for (int i = 0; i < n; i++) h = mix64(h ^ (uint64_t)(ls[i]->id + 1));
  return (uint32_t)h;
}
static LevelList *llt_find(const LLTab *t, uint32_t h, Level **ls, int n, uint32_t *slot) {
  if (!t->cap) { if (slot) *slot = 0; return NULL; }
  uint32_t i = h & (t->cap - 1);
  for (;;) {
    LevelList *l = t->a[i];
    if (!l) { if (slot) *slot = i; return NULL; }
    if (l->hash == h && l->n == n) {
      int k = 0; while (k < n && l->l[k] == ls[k]) k++;
      if (k == n) return l;
    }
    i = (i + 1) & (t->cap - 1);
  }
}
LevelList *ll_intern(Level **ls, int n) {
  uint32_t h = llhash(ls, n), i;
  LevelList *r;
  if (g_worker && (r = llt_find(&lltS, h, ls, n, NULL))) return r;
  LLTab *t = g_worker ? &lltW : &lltS;
  if ((t->used + 1) * 2 > t->cap) {
    bool pz = t == &lltS && ov_pause();
    uint32_t oc = t->cap; LevelList **ot = t->a;
    t->cap = t->cap ? 2 * t->cap : 4096; t->a = xcalloc(t->cap, sizeof(LevelList *));
    for (uint32_t j = 0; j < oc; j++) if (ot[j]) {
      uint32_t q = ot[j]->hash & (t->cap - 1);
      while (t->a[q]) q = (q + 1) & (t->cap - 1);
      t->a[q] = ot[j];
    }
    free(ot);
    ov_resume(pz);
  }
  if ((r = llt_find(t, h, ls, n, &i))) return r;
  LevelList *l = palloc(sizeof(LevelList) + n * sizeof(Level *));
  l->n = n; l->hash = h; memcpy(l->l, ls, n * sizeof(Level *));
  __atomic_store_n(&t->a[i], l, __ATOMIC_RELEASE); t->used++;
  return l;
}

void level_init(void) {
  lv_zero = lv_mk(L_ZERO, NULL, NULL, 0);
  ll_empty = ll_intern(NULL, 0);
  im_init(&eqCache, 4096);
}
void level_threadInit(void) { im_init(&eqCache, 4096); }

Level *lv_inst(const LSubst *s, int n, Level *l) {
  if (n == 0 || !l->hp) return l;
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
    case L_SUCC: params_go(l->a, v, n, cap); return;
    case L_MAX: case L_IMAX: params_go(l->a, v, n, cap); params_go(l->b, v, n, cap); return;
    default:
      if (*n == *cap) { int nc = *cap ? 2 * *cap : 8; int *nv = salloc(nc * sizeof(int)); if (*n) memcpy(nv, *v, *n * sizeof(int)); *v = nv; *cap = nc; }
      (*v)[(*n)++] = l->p;
  }
}
int lv_params(Level *l, int **out) { int *v = NULL, n = 0, cap = 0; params_go(l, &v, &n, &cap); *out = v; return n; }

bool lv_isZero(Level *l) {
  switch (l->kind) {
    case L_ZERO: return true;
    case L_SUCC: return false;
    case L_MAX: return lv_isZero(l->a) && lv_isZero(l->b);
    case L_IMAX: return lv_isZero(l->b);
    default: return false;
  }
}
static bool isNZ(Level *l) {
  switch (l->kind) {
    case L_ZERO: return false;
    case L_SUCC: return true;
    case L_MAX: return isNZ(l->a) || isNZ(l->b);
    case L_IMAX: return isNZ(l->b);
    default: return false;
  }
}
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
bool lv_leq(Level *a, Level *b) {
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
  terms_go(a, 0, &ta); terms_go(b, 0, &tb);
  bool r = true;
  for (int i = 0; i < ta.n && r; i++) if (!dominated(&tb, ta.v[i])) r = false;
  srelease(m);
  return r;
}
bool lv_eq(Level *a, Level *b) {
  if (a == b) return true;
  int x = a->id < b->id ? a->id : b->id, y = a->id < b->id ? b->id : a->id;
  uint64_t k = pair_key(x, y), v;
  if (im_find(&eqCache, k, &v)) return v != 0;
  bool r = lv_leq(a, b) && lv_leq(b, a);
  im_insert(&eqCache, k, r);
  return r;
}
bool lv_isZeroL(Level *l) { return lv_isZero(l) || lv_leq(l, lv_zero); }

void lv_toString(Str *b, Level *l) {
  switch (l->kind) {
    case L_ZERO: str_add(b, "0"); return;
    case L_SUCC: str_add(b, "("); lv_toString(b, l->a); str_add(b, "+1)"); return;
    case L_MAX: str_add(b, "max("); lv_toString(b, l->a); str_add(b, ","); lv_toString(b, l->b); str_add(b, ")"); return;
    case L_IMAX: str_add(b, "imax("); lv_toString(b, l->a); str_add(b, ","); lv_toString(b, l->b); str_add(b, ")"); return;
    default: str_add(b, name_str(l->p));
  }
}
