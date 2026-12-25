/* Terms: hash-consed nodes with nonces, a type slot, named variables, free variables,
   generations, substitution and level instantiation (term.sml). */
#include "mlc.h"

/* ---------------- variable sets ---------------- */
/* sets of variable ids are immutable and shared: a node's set is mostly its child's. They live
   in bump arenas of their own. Without g_free_dropped there is one, never freed. With it there is
   one per generation: a new set is temporary, promote and promoteEnv copy the set of a node that
   moves up, and the arenas of the dropped generations are emptied with their nodes (freeGen). */
#define F_BLOCK (1u << 22)
typedef struct { char **blk; size_t *sz; int n, cap, at; char *cur, *end; } FArena;
static FArena f_ar[3];
static size_t f_bytes = 0;
bool g_fvs_scratch = false;   /* temporary sets (certificate hypotheses) in the scratch arena */
extern bool g_free_dropped;
static Fvs *far_alloc(int g, int n) {
  FArena *A = &f_ar[g];
  size_t sz = (sizeof(Fvs) + n * sizeof(int32_t) + 7) & ~(size_t)7;
  while ((size_t)(A->end - A->cur) < sz) {
    if (A->at + 1 < A->n) { A->at++; A->cur = A->blk[A->at]; A->end = A->cur + A->sz[A->at]; continue; }
    size_t bs = sz > F_BLOCK ? sz : F_BLOCK;
    if (A->n == A->cap) { A->cap = A->cap ? 2 * A->cap : 16; A->blk = xrealloc(A->blk, A->cap * sizeof(char *)); A->sz = xrealloc(A->sz, A->cap * sizeof(size_t)); }
    A->blk[A->n] = xmalloc(bs); A->sz[A->n] = bs; f_bytes += bs; A->at = A->n++;
    A->cur = A->blk[A->at]; A->end = A->cur + bs;
  }
  Fvs *r = (Fvs *)A->cur; A->cur += sz; r->n = n; r->gen = g; return r;
}
/* empty the arena of generation g: its first block is kept, the others are given back */
static void far_reset(int g) {
  FArena *A = &f_ar[g];
  for (int i = 1; i < A->n; i++) { f_bytes -= A->sz[i]; free(A->blk[i]); }
  if (A->n) { A->n = 1; A->at = 0; A->cur = A->blk[0]; A->end = A->cur + A->sz[0]; }
}
static Fvs *fvs_alloc(int n) {
  if (g_fvs_scratch) { Fvs *r = salloc(sizeof(Fvs) + n * sizeof(int32_t)); r->n = n; r->gen = 3; return r; }
  return far_alloc(g_free_dropped ? 0 : 2, n);
}
/* the set of a node that moves up to generation g */
static Fvs *fvs_up(Fvs *a, int g) {
  if (!a || a->gen >= g) return a;
  Fvs *r = far_alloc(g, a->n); memcpy(r->v, a->v, a->n * sizeof(int32_t)); return r;
}
Fvs *fvs_from(const int32_t *v, int n) {
  if (n == 0) return NULL;
  Fvs *r = fvs_alloc(n); memcpy(r->v, v, n * sizeof(int32_t)); return r;
}
Fvs *fvs_copy(const Fvs *a) { return a ? fvs_from(a->v, a->n) : NULL; }
Fvs *fvs_single(int32_t i) { Fvs *r = fvs_alloc(1); r->v[0] = i; return r; }
bool fvs_subset(const Fvs *a, const Fvs *b) {
  int na = fvs_len(a), nb = fvs_len(b), i = 0, j = 0;
  while (i < na) {
    if (j >= nb) return false;
    if (a->v[i] == b->v[j]) { i++; j++; }
    else if (a->v[i] > b->v[j]) j++;
    else return false;
  }
  return true;
}
bool fvs_member(int32_t x, const Fvs *a) {
  int lo = 0, hi = fvs_len(a) - 1;
  while (lo <= hi) {
    int mid = (lo + hi) >> 1;
    if (a->v[mid] == x) return true;
    if (a->v[mid] < x) lo = mid + 1; else hi = mid - 1;
  }
  return false;
}
bool fvs_equal(const Fvs *a, const Fvs *b) {
  int n = fvs_len(a);
  if (n != fvs_len(b)) return false;
  return n == 0 || memcmp(a->v, b->v, n * sizeof(int32_t)) == 0;
}
Fvs *fvs_union(Fvs *a, Fvs *b) {
  if (fvs_subset(a, b)) return b;
  if (fvs_subset(b, a)) return a;
  int na = a->n, nb = b->n, i = 0, j = 0, k = 0;
  Fvs *r = fvs_alloc(na + nb);
  while (i < na && j < nb) {
    if (a->v[i] < b->v[j]) r->v[k++] = a->v[i++];
    else if (b->v[j] < a->v[i]) r->v[k++] = b->v[j++];
    else { r->v[k++] = a->v[i++]; j++; }
  }
  while (i < na) r->v[k++] = a->v[i++];
  while (j < nb) r->v[k++] = b->v[j++];
  r->n = k;   /* the tail of the block is left unused */
  return r;
}
Fvs *fvs_remove(int32_t x, Fvs *a) {
  if (!fvs_member(x, a)) return a;
  if (a->n == 1) return NULL;
  Fvs *r = fvs_alloc(a->n - 1); int k = 0;
  for (int i = 0; i < a->n; i++) if (a->v[i] != x) r->v[k++] = a->v[i];
  return r;
}

/* ---------------- node tables ---------------- */
/* a slot: the node's address in the low 48 bits, the upper half of its hash above it, so that a search looks at a node
   only if that agrees (a miss of the processor's cache otherwise) */
typedef struct { uint64_t *a; uint32_t cap; uint64_t cnt; } TTable;
#define TT_PTR(s) ((Term *)(uintptr_t)((s) & 0xffffffffffffULL))
#define TT_SLOT(x) ((uint64_t)(uintptr_t)(x) | (uint64_t)((x)->hash >> 16) << 48)
static TTable permT, envT, tempT;
static void tt_init(TTable *t, uint32_t cap) { t->cap = cap; t->cnt = 0; t->a = xcalloc(cap, sizeof(uint64_t)); }
static void tt_insert(TTable *t, Term *x) {
  if ((t->cnt + 1) * 2 > t->cap) {
    uint32_t oc = t->cap; uint64_t *oa = t->a;
    t->cap = oc * 2; t->a = xcalloc(t->cap, sizeof(uint64_t));
    for (uint32_t j = 0; j < oc; j++) if (oa[j]) {
      uint32_t i = TT_PTR(oa[j])->hash & (t->cap - 1);
      while (t->a[i]) i = (i + 1) & (t->cap - 1);
      t->a[i] = oa[j];
    }
    free(oa);
  }
  uint32_t i = x->hash & (t->cap - 1);
  while (t->a[i]) i = (i + 1) & (t->cap - 1);
  t->a[i] = TT_SLOT(x); t->cnt++;
}

uint64_t g_built = 0, g_found = 0;
static uint32_t counter = 0;
static int32_t freshCounter = 0;
/* the ids below RENAME_TOP are the renamings of binders that substitution makes to avoid capture */
#define RENAME_TOP (INT32_MIN + (1 << 30))
int32_t freshId(void) {
  if (freshCounter == RENAME_TOP + 1) fatal("fresh variable ids exhausted");
  return --freshCounter;
}
/* a binder i renamed to avoid capturing the variables of avoid and the free variables of its
   body: a function of i and those sets, never a counter, so that the same substitution
   gives the same term (and the equal terms of two unfoldings are shared, not alpha-equal) */
static int32_t renameId(int32_t i, const Fvs *avoid, const Fvs *body) {
  for (uint64_t k = 0;; k++) {
    int32_t c = INT32_MIN + 1 + (int32_t)(mix64(((uint64_t)(uint32_t)i << 24) ^ k) & ((1u << 30) - 2));
    if (!fvs_member(c, avoid) && !fvs_member(c, body)) return c;
  }
}

/* node pool */
static Term *t_free = NULL;
static size_t t_bytes = 0;
size_t term_bytes(void) { return t_bytes + f_bytes; }
size_t fvs_bytes(void) { return f_bytes; }
#define T_BLOCK 65536
#define K_FREE 0xFF            /* the kind of a node on the free list */
static Term **t_blocks = NULL; static int t_nblocks = 0, t_capblocks = 0;
bool g_free_dropped = false;   /* the nodes of a dropped tier go back to the pool (relevelling) */
static Term *t_alloc(void) {
  if (!t_free) {
    int n = T_BLOCK;
    Term *blk = xmalloc(n * sizeof(Term)); t_bytes += n * sizeof(Term);
    for (int i = 0; i < n; i++) { *(Term **)&blk[i] = i < n - 1 ? &blk[i + 1] : NULL; blk[i].kind = K_FREE; }
    t_free = blk;
    if (t_nblocks == t_capblocks) { t_capblocks = t_capblocks ? 2 * t_capblocks : 64; t_blocks = xrealloc(t_blocks, t_capblocks * sizeof(Term *)); }
    t_blocks[t_nblocks++] = blk;
  }
  Term *r = t_free; t_free = *(Term **)r; return r;
}
/* the nodes of generation g and below, whose tables were dropped, back to the pool; nothing may
   refer to them any more: the caches of their tier are cleared by the caller, and the type slots
   of the nodes that stay are cleared here */
static Term **t_tmp = NULL; static size_t t_ntmp = 0, t_captmp = 0;   /* the nodes made since the last drop */
static Term **t_unk; static size_t t_nunk;
static void freeGen(int g) {
  if (!g_free_dropped) return;
  far_reset(0); if (g >= 1) far_reset(1);
  if (g == 0) {
    /* a temporary node is never the type of a node of a tier above (placeTy, promote) */
    for (size_t i = 0; i < t_ntmp; i++) {
      Term *t = t_tmp[i];
      if (t->kind == K_FREE || t->gen > 0) continue;
      if (t->kind == K_LIT) mpz_clear(t->u.n);
      t->kind = K_FREE; *(Term **)t = t_free; t_free = t;
    }
    t_ntmp = 0;
    return;
  }
  t_ntmp = 0;
  { size_t k = 0; for (size_t i = 0; i < t_nunk; i++) if (t_unk[i]->gen > g) t_unk[k++] = t_unk[i]; t_nunk = k; }
  for (int b = 0; b < t_nblocks; b++) {
    Term *blk = t_blocks[b];
    for (int i = 0; i < T_BLOCK; i++) {
      Term *t = &blk[i];
      if (t->kind != K_FREE && t->gen > g && t->ty && t->ty->gen <= g) t->ty = NULL;
    }
  }
  for (int b = 0; b < t_nblocks; b++) {
    Term *blk = t_blocks[b];
    for (int i = 0; i < T_BLOCK; i++) {
      Term *t = &blk[i];
      if (t->kind == K_FREE || t->gen > g) continue;
      if (t->kind == K_LIT) mpz_clear(t->u.n);
      t->kind = K_FREE; *(Term **)t = t_free; t_free = t;
    }
  }
}

static uint32_t hashNode(const Term *n) {
  uint64_t h = (uint64_t)(n->kind + 1) * 0x9E3779B97F4A7C15ULL;
  switch (n->kind) {
    case K_SORT: h = mix64(h ^ (uint64_t)n->u.l->id); break;
    case K_CONST: h = mix64(h ^ (uint64_t)(uint32_t)n->x); h = mix64(h ^ n->u.ls->hash); break;
    case K_VAR:
      h = mix64(h ^ (uint64_t)(uint32_t)n->x); h = mix64(h ^ n->u.c.a->id);
      h = mix64(h ^ (n->u.c.b ? (uint64_t)n->u.c.b->id + 1 : 0)); break;
    case K_APP: case K_LAM: case K_PI: case K_LET:
      h = mix64(h ^ n->u.c.a->id); h = mix64(h ^ ((uint64_t)n->u.c.b->id << 1)); break;
    case K_LIT: h = mix64(h ^ mpz_fdiv_ui(n->u.n, 1000000007UL)); break;
    case K_PROJ: h = mix64(h ^ (uint64_t)(uint32_t)n->u.pj.s); h = mix64(h ^ (uint64_t)n->x); h = mix64(h ^ n->u.pj.e->id); break;
  }
  return (uint32_t)h;
}
static bool eqNode(const Term *n, const Term *m) {
  if (n->kind != m->kind) return false;
  switch (n->kind) {
    case K_SORT: return n->u.l == m->u.l;
    case K_CONST: return n->x == m->x && n->u.ls == m->u.ls;
    case K_VAR: return n->x == m->x && n->u.c.a == m->u.c.a && n->u.c.b == m->u.c.b;
    case K_APP: case K_LAM: case K_PI: case K_LET: return n->u.c.a == m->u.c.a && n->u.c.b == m->u.c.b;
    case K_LIT: return mpz_cmp(n->u.n, m->u.n) == 0;
    case K_PROJ: return n->u.pj.s == m->u.pj.s && n->x == m->x && n->u.pj.e == m->u.pj.e;
  }
  return false;
}
static Term *tt_find(const TTable *t, uint32_t h, const Term *n) {
  uint32_t i = h & (t->cap - 1); uint64_t tag = h >> 16;
  for (;;) {
    uint64_t s = t->a[i];
    if (!s) return NULL;
    if (s >> 48 == tag) { Term *x = TT_PTR(s); if (x->hash == h && eqNode(n, x)) return x; }
    i = (i + 1) & (t->cap - 1);
  }
}

static inline int imin(int a, int b) { return a < b ? a : b; }
static int minGen(const Term *n) {
  switch (n->kind) {
    case K_VAR: return n->u.c.b ? imin(n->u.c.a->gen, n->u.c.b->gen) : n->u.c.a->gen;
    case K_APP: case K_LAM: case K_PI: case K_LET: return imin(n->u.c.a->gen, n->u.c.b->gen);
    case K_PROJ: return n->u.pj.e->gen;
    default: return 2;
  }
}
static Term *findNode(uint32_t h, const Term *n) {
  int g = minGen(n);
  Term *r;
  if (g >= 2 && (r = tt_find(&permT, h, n))) return r;
  if (g >= 1 && (r = tt_find(&envT, h, n))) return r;
  return tt_find(&tempT, h, n);
}

static Fvs *binderFvs(const Term *v, const Term *b) {
  Fvs *tv = v->u.c.b ? fvs_union(v->u.c.a->fvs, v->u.c.b->fvs) : v->u.c.a->fvs;
  return fvs_union(tv, fvs_remove(v->x, b->fvs));
}
static Fvs *computeFvs(const Term *n) {
  switch (n->kind) {
    case K_VAR: {
      Fvs *tv = n->u.c.b ? fvs_union(n->u.c.a->fvs, n->u.c.b->fvs) : n->u.c.a->fvs;
      if (fvs_member(n->x, tv)) return tv;
      /* union ([i], tv) */
      int k = fvs_len(tv), j = 0;
      Fvs *r = fvs_alloc(k + 1);
      while (j < k && tv->v[j] < n->x) { r->v[j] = tv->v[j]; j++; }
      r->v[j] = n->x;
      for (; j < k; j++) r->v[j + 1] = tv->v[j];
      return r;
    }
    case K_APP: return fvs_union(n->u.c.a->fvs, n->u.c.b->fvs);
    case K_LAM: case K_PI: case K_LET: return binderFvs(n->u.c.a, n->u.c.b);
    case K_PROJ: return n->u.pj.e->fvs;
    default: return NULL;
  }
}
static bool computeLp(const Term *n) {
  switch (n->kind) {
    case K_SORT: return n->u.l->hp;
    case K_CONST: for (int i = 0; i < n->u.ls->n; i++) if (n->u.ls->l[i]->hp) return true; return false;
    case K_LIT: return false;
    case K_VAR: return n->u.c.a->lp || (n->u.c.b && n->u.c.b->lp);
    case K_APP: case K_LAM: case K_PI: case K_LET: return n->u.c.a->lp || n->u.c.b->lp;
    case K_PROJ: return n->u.pj.e->lp;
  }
  return false;
}

static bool computeHu(const Term *n) {
  switch (n->kind) {
    case K_SORT: return n->u.l->hu;
    case K_CONST: for (int i = 0; i < n->u.ls->n; i++) if (n->u.ls->l[i]->hu) return true; return false;
    case K_VAR: return n->u.c.a->pad || (n->u.c.b && n->u.c.b->pad);
    case K_APP: case K_LAM: case K_PI: case K_LET: return n->u.c.a->pad || n->u.c.b->pad;
    case K_PROJ: return n->u.pj.e->pad;
    default: return false;
  }
}
/* the nodes with unknowns that left the temporary tier in this unit */
static Term **t_unk = NULL; static size_t t_nunk = 0, t_capunk = 0;
static void noteUnk(Term *t) {
  if (!rl_recycle || !t->pad) return;
  if (t_nunk == t_capunk) { t_capunk = t_capunk ? 2 * t_capunk : 1 << 16; t_unk = xrealloc(t_unk, t_capunk * sizeof(Term *)); }
  t_unk[t_nunk++] = t;
}
static Term *mk(Term *key) {
  uint32_t h = hashNode(key);
  Term *r = findNode(h, key);
  if (r) { g_found++; return r; }
  if (counter == UINT32_MAX) fatal("node ids exhausted");
  Term *t = t_alloc();
  t->id = counter++; t->hash = h; t->kind = key->kind; t->gen = 0; t->pad = 0; t->x = key->x; t->ty = NULL;
  if (key->kind == K_LIT) mpz_init_set(t->u.n, key->u.n);
  else t->u = key->u;
  t->fvs = computeFvs(t);
  t->lp = computeLp(t);
  t->pad = computeHu(t);
  g_built++; cfg.declNodes++;
  if (g_free_dropped) {
    if (t_ntmp == t_captmp) { t_captmp = t_captmp ? 2 * t_captmp : 1 << 20; t_tmp = xrealloc(t_tmp, t_captmp * sizeof(Term *)); }
    t_tmp[t_ntmp++] = t;
  }
  tt_insert(&tempT, t);
  return t;
}
static Term *lookupKey(Term *key) { return findNode(hashNode(key), key); }

Term *mkSort(Level *l) { Term k; k.kind = K_SORT; k.x = 0; k.u.l = l; return mk(&k); }
Term *mkConst(int c, LevelList *ls) { Term k; k.kind = K_CONST; k.x = c; k.u.ls = ls; return mk(&k); }
Term *mkConstL(int c, Level **ls, int n) { return mkConst(c, ll_intern(ls, n)); }
Term *mkVar(int32_t i, Term *ty, Term *val) { Term k; k.kind = K_VAR; k.x = i; k.u.c.a = ty; k.u.c.b = val; return mk(&k); }
static Term *mk2(int kind, Term *a, Term *b) { Term k; k.kind = kind; k.x = 0; k.u.c.a = a; k.u.c.b = b; return mk(&k); }
Term *mkApp(Term *f, Term *a) { return mk2(K_APP, f, a); }
Term *mkLam(Term *v, Term *b) { return mk2(K_LAM, v, b); }
Term *mkPi(Term *v, Term *b) { return mk2(K_PI, v, b); }
Term *mkLet(Term *v, Term *b) { return mk2(K_LET, v, b); }
Term *mkLit(const mpz_t n) { Term k; k.kind = K_LIT; k.x = 0; k.u.n[0] = n[0]; return mk(&k); }
Term *mkLitUi(unsigned long n) { mpz_t z; mpz_init_set_ui(z, n); Term *r = mkLit(z); mpz_clear(z); return r; }
Term *mkProj(int s, int i, Term *e) { Term k; k.kind = K_PROJ; k.x = i; k.u.pj.s = s; k.u.pj.e = e; return mk(&k); }
Term *mkApps(Term *f, Term **args, int n) { for (int i = 0; i < n; i++) f = mkApp(f, args[i]); return f; }
Term *lookupApp(Term *f, Term *a) { Term k; k.kind = K_APP; k.x = 0; k.u.c.a = f; k.u.c.b = a; return lookupKey(&k); }
Term *lookupVar(int32_t i, Term *ty, Term *val) { Term k; k.kind = K_VAR; k.x = i; k.u.c.a = ty; k.u.c.b = val; return lookupKey(&k); }
Term *lookupPi(Term *v, Term *b) { Term k; k.kind = K_PI; k.x = 0; k.u.c.a = v; k.u.c.b = b; return lookupKey(&k); }
Term *lookupProj(int s, int i, Term *e) { Term k; k.kind = K_PROJ; k.x = i; k.u.pj.s = s; k.u.pj.e = e; return lookupKey(&k); }

Term *varVal(Term *v) {
  if (v->kind != K_VAR) raise_fail("not a variable");
  if (!v->u.c.b) raise_fail("not a let variable");
  return v->u.c.b;
}

int children(Term *t, Term *out[2]) {
  switch (t->kind) {
    case K_VAR: out[0] = t->u.c.a; if (t->u.c.b) { out[1] = t->u.c.b; return 2; } return 1;
    case K_APP: case K_LAM: case K_PI: case K_LET: out[0] = t->u.c.a; out[1] = t->u.c.b; return 2;
    case K_PROJ: out[0] = t->u.pj.e; return 1;
    default: return 0;
  }
}

Spine spine(Term *t) {
  Spine s; int n = 0; Term *x = t;
  while (x->kind == K_APP) { n++; x = x->u.c.a; }
  s.h = x; s.n = n; s.args = salloc((n ? n : 1) * sizeof(Term *));
  x = t;
  for (int i = n - 1; i >= 0; i--) { s.args[i] = x->u.c.b; x = x->u.c.a; }
  return s;
}
Term *headOf(Term *t) { while (t->kind == K_APP) t = t->u.c.a; return t; }

/* After each declaration nothing is left of what was found out while it was solved (tc_unitEnd): which terms and types would stay depends on the
   modules that the process has solved before. MLCHECK_RL_FORGET=0: they stay until the module's end. Here the nodes that stay and have a type */
bool rl_forget = false;
static Term **t_typed = NULL; static size_t t_ntyped = 0, t_captyped = 0;
void noteTyped(Term *t) {
  if (!rl_forget || !t->ty) return;
  if (t_ntyped == t_captyped) { t_captyped = t_captyped ? 2 * t_captyped : 1 << 16; t_typed = xrealloc(t_typed, t_captyped * sizeof(Term *)); }
  t_typed[t_ntyped++] = t;
}
void forgetTyped(void) { for (size_t i = 0; i < t_ntyped; i++) t_typed[i]->ty = NULL; t_ntyped = 0; }
/* into the permanent table, with what it refers to; a type kept only if it is permanent */
void promote(Term *t) {
  if (isPerm(t)) return;
  t->gen = 2;
  tt_insert(&permT, t); noteUnk(t);
  Term *cs[2]; int n = children(t, cs);
  Fvs *of[2]; for (int i = 0; i < n; i++) of[i] = cs[i]->fvs;
  for (int i = 0; i < n; i++) promote(cs[i]);
  if (t->fvs && t->fvs->gen < 2) {
    Fvs *r = NULL;
    for (int i = 0; i < n; i++) if (of[i] == t->fvs) r = cs[i]->fvs;   /* shared with a child: stays shared */
    t->fvs = r ? r : fvs_up(t->fvs, 2);
  }
  if (t->ty && !isPerm(t->ty)) t->ty = NULL;
  noteTyped(t);
}
/* into the generation of the environment caches */
void promoteEnv(Term *t) {
  if (isEnv(t)) return;
  t->gen = 1;
  tt_insert(&envT, t); noteUnk(t);
  Term *cs[2]; int n = children(t, cs);
  Fvs *of[2]; for (int i = 0; i < n; i++) of[i] = cs[i]->fvs;
  for (int i = 0; i < n; i++) promoteEnv(cs[i]);
  if (t->fvs && t->fvs->gen < 1) {
    Fvs *r = NULL;
    for (int i = 0; i < n; i++) if (of[i] == t->fvs) r = cs[i]->fvs;
    t->fvs = r ? r : fvs_up(t->fvs, 1);
  }
  if (t->ty && !isEnv(t->ty)) t->ty = NULL;
  noteTyped(t);
}

void term_init(void) {
  tt_init(&permT, 65536); tt_init(&envT, 65536); tt_init(&tempT, 65536);
}

/* dropped tables: their nodes are not freed (a dropped node may still be referred to, as in the
   SML version, where only sharing is lost) */
/* x out of the table (linear probing: the entries after it move back) */
static void tt_remove(TTable *t, Term *x) {
  uint32_t m = t->cap - 1, i = x->hash & m;
  while (t->a[i] && TT_PTR(t->a[i]) != x) i = (i + 1) & m;
  if (!t->a[i]) return;
  t->cnt--;
  uint32_t j = i;
  for (;;) {
    j = (j + 1) & m;
    Term *y = TT_PTR(t->a[j]);
    if (!y) break;
    uint32_t k = y->hash & m;
    /* y stays if its home k lies cyclically in (i, j] */
    if (i <= j ? (i < k && k <= j) : (i < k || k <= j)) continue;
    t->a[i] = t->a[j]; i = j;
  }
  t->a[i] = 0;
}
/* the end of a relevelling unit, after the temporary tier was dropped: the nodes in which the
   unit's unknowns occur leave the tables and go back to the pool. Nothing refers to them: the
   declarations were patched, the caches of the temporary tier cleared, the entries of the
   environment caches about them have keys (ids) that no node has again, and a node without
   unknowns has no child and no type with them. */
void dropUnknownNodes(void) {
  for (size_t i = 0; i < t_nunk; i++) {
    Term *t = t_unk[i];
    if (t->kind == K_FREE) continue;
    tt_remove(&permT, t); tt_remove(&envT, t);
    t->kind = K_FREE; *(Term **)t = t_free; t_free = t;
  }
  t_nunk = 0;
}
extern bool g_free_dropped;
void clearTemp(void) { if (cfg.keepTerms) return; free(tempT.a); tt_init(&tempT, 65536); if (g_free_dropped) freeGen(0); }
void clearEnvGen(void) {
  free(envT.a); tt_init(&envT, 65536);
  for (uint32_t i = 0; i < permT.cap; i++) {
    Term *t = TT_PTR(permT.a[i]);
    if (t && t->ty && !isPerm(t->ty)) t->ty = NULL;
  }
  if (g_free_dropped) { free(tempT.a); tt_init(&tempT, 65536); freeGen(1); }
}
/* Node ids are 32 bits and are not used again; a whole cone makes about as many nodes as there are ids.
   renumberPerm, called between declarations right after the environment caches and both lower tiers were
   dropped (so only permanent nodes are in use and no cache holds an id), gives the permanent nodes the ids
   0..n-1 in their old order (children before parents), recomputes their hashes (which use the children's
   ids) and rebuilds the table. */
uint32_t nodeCounter(void) { return counter; }
static int idCmp(const void *x, const void *y) { uint32_t a = (*(Term *const *)x)->id, b = (*(Term *const *)y)->id; return a < b ? -1 : a > b; }
void renumberPerm(void) {
  size_t n = 0; Term **v = xmalloc((permT.cnt ? permT.cnt : 1) * sizeof(Term *));
  for (uint32_t i = 0; i < permT.cap; i++) if (permT.a[i]) v[n++] = TT_PTR(permT.a[i]);
  qsort(v, n, sizeof(Term *), idCmp);
  uint32_t cap = permT.cap;
  free(permT.a); tt_init(&permT, cap);
  for (size_t i = 0; i < n; i++) { v[i]->id = (uint32_t)i; v[i]->hash = hashNode(v[i]); tt_insert(&permT, v[i]); }
  counter = (uint32_t)n;
  free(v);
}
/* the types kept at the permanent nodes: whnf passes the type of a term on to what it reduces to, so a kept type can name
   what the node itself does not, also a constant of a module that comes later (a parallel run) */
void dropTypes(void) { for (uint32_t i = 0; i < permT.cap; i++) { Term *t = TT_PTR(permT.a[i]); if (t) t->ty = NULL; } }
uint64_t envGenCount(void) { return envT.cnt; }
uint64_t tempCount(void) { return tempT.cnt; }
uint64_t permCount(void) { return permT.cnt; }
void reclaim(void) {}

/* ---------------- substitution ---------------- */
typedef struct { const SigmaE *sig; int n; Fvs *rfv; IMap memo; } SubstCtx;
static Term *subst_go(SubstCtx *c, Term *t);
static Term *substGo(const SigmaE *sig, int n, Fvs *rfv, Term *t0) {
  SubstCtx c; c.sig = sig; c.n = n; c.rfv = rfv;
  im_init_s(&c.memo, 64);
  return subst_go(&c, t0);
}
static bool touches(SubstCtx *c, Term *t) {
  Fvs *fv = t->fvs;
  if (!fv) return false;
  for (int k = 0; k < c->n; k++) if (fvs_member(c->sig[k].i, fv)) return true;
  return false;
}
static Term *subst_binder(SubstCtx *c, int kind, Term *v, Term *b) {
  int32_t i = v->x; Term *ty = v->u.c.a, *vo = v->u.c.b;
  Term *ty2 = subst_go(c, ty);
  Term *vo2 = vo ? subst_go(c, vo) : NULL;
  bool capture = fvs_member(i, c->rfv);
  bool same = !capture && ty2 == ty && (!vo || !vo2 || vo == vo2);
  Term *v2 = same ? v : mkVar(capture ? renameId(i, c->rfv, b->fvs) : i, ty2, vo2);
  bool shadow = false;
  for (int k = 0; k < c->n; k++) if (c->sig[k].i == i) { shadow = true; break; }
  Term *b2;
  if (same && !shadow) b2 = subst_go(c, b);
  else {
    SigmaE *sig2 = salloc((c->n + 1) * sizeof(SigmaE)); int m = 0;
    if (!same) { sig2[m].i = i; sig2[m].t = v2; m++; }
    for (int k = 0; k < c->n; k++) if (c->sig[k].i != i) sig2[m++] = c->sig[k];
    if (m == 0) b2 = b;
    else b2 = substGo(sig2, m, same ? c->rfv : fvs_union(v2->fvs, c->rfv), b);
  }
  return mk2(kind, v2, b2);
}
static Term *subst_go1(SubstCtx *c, Term *t) {
  tick();
  switch (t->kind) {
    case K_VAR:
      for (int k = 0; k < c->n; k++) if (c->sig[k].i == t->x) return c->sig[k].t;
      return t;
    case K_APP: { Term *f = subst_go(c, t->u.c.a); Term *a = subst_go(c, t->u.c.b); return mkApp(f, a); }
    case K_LAM: case K_PI: case K_LET: return subst_binder(c, t->kind, t->u.c.a, t->u.c.b);
    case K_PROJ: { Term *e = subst_go(c, t->u.pj.e); return mkProj(t->u.pj.s, t->x, e); }
    default: return t;
  }
}
static Term *subst_go(SubstCtx *c, Term *t) {
  if (!touches(c, t)) return t;
  uint64_t r;
  if (im_find(&c->memo, t->id, &r)) return (Term *)(uintptr_t)r;
  Term *x = subst_go1(c, t);
  im_insert(&c->memo, t->id, (uint64_t)(uintptr_t)x);
  /* a substitution keeps whether a term is a proof: a level instance's reduct keeps its origin */
  if (cert_on && x != t && (x->kind == K_APP || x->kind == K_LAM || x->kind == K_LET || x->kind == K_PROJ)
      && cert_hasOrigin(t))
    cert_levelOrigin(x, t);
  return x;
}
Term *substMany(const SigmaE *sig, int n, Term *t) {
  if (n == 0) return t;
  bool dom = false;
  for (int k = 0; k < n; k++) if (fvs_member(sig[k].i, t->fvs)) { dom = true; break; }
  if (!dom) return t;
  size_t m = smark();
  Fvs *rfv = NULL;
  for (int k = 0; k < n; k++) rfv = fvs_union(sig[k].t->fvs, rfv);
  Term *r = substGo(sig, n, rfv, t);
  srelease(m);
  return r;
}

/* ---------------- level instantiation ---------------- */
typedef struct { const LSubst *s; int n; IMap memo; } InstCtx;
bool g_padConsts = false;
static Term *il_go(InstCtx *c, Term *t);
static Term *il_go1(InstCtx *c, Term *t) {
  tick();
  switch (t->kind) {
    case K_SORT: return mkSort(lv_inst(c->s, c->n, t->u.l));
    case K_CONST: {
      LevelList *ls = t->u.ls;
      int n = ls->n;
      CDecl *d = g_padConsts ? lookup(t->x) : NULL;
      if (d && d->nlps > n) n = d->nlps;   /* a reference inside the unit that has just got seed parameters */
      Level **v = salloc((n ? n : 1) * sizeof(Level *));
      for (int i = 0; i < ls->n; i++) v[i] = lv_inst(c->s, c->n, ls->l[i]);
      for (int i = ls->n; i < n; i++) v[i] = lv_param(d->lps[i]);
      return mkConstL(t->x, v, n);
    }
    case K_VAR: { Term *ty = il_go(c, t->u.c.a); Term *v = t->u.c.b ? il_go(c, t->u.c.b) : NULL; return mkVar(t->x, ty, v); }
    case K_APP: case K_LAM: case K_PI: case K_LET: {
      Term *a = il_go(c, t->u.c.a); Term *b = il_go(c, t->u.c.b); return mk2(t->kind, a, b);
    }
    case K_PROJ: { Term *e = il_go(c, t->u.pj.e); return mkProj(t->u.pj.s, t->x, e); }
    default: return t;
  }
}
static Term *il_go(InstCtx *c, Term *t) {
  if (!t->lp && c->s != rl_strip && !g_padConsts) return t;
  uint64_t r;
  if (im_find(&c->memo, t->id, &r)) return (Term *)(uintptr_t)r;
  Term *x = il_go1(c, t);
  im_insert(&c->memo, t->id, (uint64_t)(uintptr_t)x);
  if (cert_on && x != t && (x->kind == K_APP || x->kind == K_LAM || x->kind == K_LET || x->kind == K_PROJ))
    cert_levelOrigin(x, t);
  return x;
}
Term *instLevels(const LSubst *s, int n, Term *t) {
  if (n == 0) return t;
  size_t m = smark();
  InstCtx c; c.s = s; c.n = n; im_init_s(&c.memo, 64);
  Term *r = il_go(&c, t);
  srelease(m);
  return r;
}

/* ---------------- printing ---------------- */
static void var_name(Str *b, int32_t i) {
  if (i < 0) str_addf(b, "x'%ld", -(long)i); else str_addf(b, "x%ld", (long)i);
}
void term_toString(Str *b, int depth, Term *t) {
  if (depth <= 0) { str_add(b, "..."); return; }
  int d = depth - 1;
  switch (t->kind) {
    case K_SORT: str_add(b, "Sort "); lv_toString(b, t->u.l); return;
    case K_CONST:
      str_add(b, name_str(t->x));
      if (t->u.ls->n) {
        str_add(b, ".{");
        for (int i = 0; i < t->u.ls->n; i++) { if (i) str_add(b, ","); lv_toString(b, t->u.ls->l[i]); }
        str_add(b, "}");
      }
      return;
    case K_VAR: var_name(b, t->x); return;
    case K_APP: str_add(b, "("); term_toString(b, d, t->u.c.a); str_add(b, " "); term_toString(b, d, t->u.c.b); str_add(b, ")"); return;
    case K_LAM:
      str_add(b, "(fun "); term_toString(b, d, t->u.c.a); str_add(b, " : "); term_toString(b, d, varTy(t->u.c.a));
      str_add(b, " => "); term_toString(b, d, t->u.c.b); str_add(b, ")"); return;
    case K_PI:
      str_add(b, "(("); term_toString(b, d, t->u.c.a); str_add(b, " : "); term_toString(b, d, varTy(t->u.c.a));
      str_add(b, ") -> "); term_toString(b, d, t->u.c.b); str_add(b, ")"); return;
    case K_LET:
      str_add(b, "(let "); term_toString(b, d, t->u.c.a); str_add(b, " := "); term_toString(b, d, varVal(t->u.c.a));
      str_add(b, "; "); term_toString(b, d, t->u.c.b); str_add(b, ")"); return;
    case K_LIT: { char *s = mpz_get_str(NULL, 10, t->u.n); str_add(b, s); free(s); return; }
    case K_PROJ: term_toString(b, d, t->u.pj.e); str_add(b, "."); str_add(b, name_str(t->u.pj.s)); str_addf(b, ".%d", t->x); return;
  }
}
char *term_str(int depth, Term *t) { Str b; str_init(&b); term_toString(&b, depth, t); return b.s; }
