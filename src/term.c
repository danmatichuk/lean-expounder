/* Terms: hash-consed nodes with nonces, a type slot, named variables, free variables,
   generations, substitution and level instantiation (term.sml). */
#include "expounder.h"

/* ---------------- variable sets ---------------- */
/* sets of variable ids are immutable and shared: a node's set is mostly its child's. They live
   in a bump arena of their own (never freed). */
static TLS char *f_cur = NULL, *f_end = NULL;
static size_t f_bytes = 0;
/* a worker's blocks, freed when it frees its nodes (all its nodes are of the proof tier) */
typedef struct FvBlk { struct FvBlk *next; size_t size; } FvBlk;
static TLS FvBlk *f_blocks = NULL;
TLS bool g_fvs_scratch = false;   /* temporary sets (derivation hypotheses) in the scratch arena */
static Fvs *fvs_alloc(int n) {
  if (g_fvs_scratch) { Fvs *r = salloc(sizeof(Fvs) + n * sizeof(int32_t)); r->n = n; return r; }
  size_t sz = (sizeof(Fvs) + n * sizeof(int32_t) + 7) & ~(size_t)7;
  if ((size_t)(f_end - f_cur) < sz) {
    size_t bs = sz > (1u << 22) ? sz : (1u << 22);
    if (g_worker) {
      FvBlk *b = xmalloc(sizeof(FvBlk) + bs); b->next = f_blocks; b->size = bs; f_blocks = b;
      f_cur = (char *)(b + 1);
    } else f_cur = xmalloc(bs);
    f_end = f_cur + bs; ATOMIC_ADD(f_bytes, bs); g_my_bytes += (long)bs;
  }
  Fvs *r = (Fvs *)f_cur; f_cur += sz; r->n = n; return r;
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
typedef struct { Term **a; uint32_t cap; uint64_t cnt; } TTable;
/* permT and envT are the main thread's (read by workers, which never add to them); tempT the
   thread's own */
static size_t tt_bytes = 0;
static void tt_init(TTable *t, uint32_t cap) { t->cap = cap; t->cnt = 0; t->a = xcalloc(cap, sizeof(Term *)); ATOMIC_ADD(tt_bytes, (size_t)cap * sizeof(Term *)); }
static void tt_free(TTable *t) { free(t->a); ATOMIC_SUB(tt_bytes, (size_t)t->cap * sizeof(Term *)); t->a = NULL; }
static TTable permT, envT; static TLS TTable tempT;
static void tt_insert(TTable *t, Term *x) {
  if ((t->cnt + 1) * 2 > t->cap) {
    /* the permanent table is read by workers: grown while they are paused */
    bool pz = t == &permT && ov_pause();
    uint32_t oc = t->cap; Term **oa = t->a;
    t->cap = oc * 2; t->a = xcalloc(t->cap, sizeof(Term *)); ATOMIC_ADD(tt_bytes, (size_t)oc * sizeof(Term *));
    for (uint32_t j = 0; j < oc; j++) if (oa[j]) {
      uint32_t i = oa[j]->hash & (t->cap - 1);
      while (t->a[i]) i = (i + 1) & (t->cap - 1);
      t->a[i] = oa[j];
    }
    free(oa);
    ov_resume(pz);
  }
  uint32_t i = x->hash & (t->cap - 1);
  while (t->a[i]) i = (i + 1) & (t->cap - 1);
  __atomic_store_n(&t->a[i], x, __ATOMIC_RELEASE); t->cnt++;
}

TLS uint64_t g_built = 0, g_found = 0;
/* node ids: taken from counter in blocks, so that the threads' nodes have distinct ids and the
   main thread alone numbers them as before */
static uint64_t counter = 0;
static TLS uint64_t idNext = 0, idEnd = 0;
#define ID_BLOCK 4096
/* ids are 32 bits wide (two make a key) and a freed node's is not reused while the process goes
   on, so a long run would end at 4.3e9 nodes: term_idsAgain starts the counter again where
   nothing but permanent nodes is left, and the blocks with an id of one of those (a bit each)
   are passed over from then on. The same for the fresh variables below */
static uint8_t *idTaken = NULL, *freshTaken = NULL;
static void idBlock(void) {
  for (;;) {
    uint64_t b = ATOMIC_ADD(counter, ID_BLOCK), k = b / ID_BLOCK;
    if (b + ID_BLOCK > UINT32_MAX) fatal("node ids exhausted");
    if (idTaken && (idTaken[k >> 3] >> (k & 7) & 1)) continue;
    idNext = b; idEnd = b + ID_BLOCK; return;
  }
}
static int32_t freshCounter = 0;
/* the ids below RENAME_TOP are the renamings of binders that substitution makes to avoid capture */
#define RENAME_TOP (INT32_MIN + (1 << 30))
int32_t freshId(void) {
  for (;;) {
    int32_t i = g_worker || g_overlap ? ATOMIC_SUB(freshCounter, 1) - 1 : --freshCounter;
    if (i <= RENAME_TOP) fatal("fresh variable ids exhausted");
    uint32_t k = (uint32_t)(-(int64_t)i) / ID_BLOCK;
    if (!freshTaken || !(freshTaken[k >> 3] >> (k & 7) & 1)) return i;
  }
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
static TLS Term *t_free = NULL;
static size_t t_bytes = 0;
/* freed nodes in chunks of POOL_CHUNK, shared by the threads: a node a worker freed is taken
   by any thread before new memory is asked for. Their bytes are not counted as in use */
#define POOL_CHUNK 65536
typedef struct PChunk { struct PChunk *next; } PChunk;   /* the chunk's first node, its nodes linked */
static PChunk *pool = NULL; static size_t poolBytes = 0; static int poolLock = 0;
static void poolPush(Term *first) {
  while (__atomic_exchange_n(&poolLock, 1, __ATOMIC_ACQUIRE)) ;
  /* the first node's link field holds the chunk's list of nodes; the chunk link is its second word */
  ((PChunk **)first)[1] = pool; pool = (PChunk *)first; poolBytes += POOL_CHUNK * sizeof(Term);
  __atomic_store_n(&poolLock, 0, __ATOMIC_RELEASE);
}
static Term *poolPop(void) {
  if (!__atomic_load_n(&pool, __ATOMIC_RELAXED)) return NULL;
  while (__atomic_exchange_n(&poolLock, 1, __ATOMIC_ACQUIRE)) ;
  Term *t = (Term *)pool;
  if (t) { pool = ((PChunk **)t)[1]; poolBytes -= POOL_CHUNK * sizeof(Term); }
  __atomic_store_n(&poolLock, 0, __ATOMIC_RELEASE);
  return t;
}
size_t term_bytes(void) { return t_bytes - __atomic_load_n(&poolBytes, __ATOMIC_RELAXED) + f_bytes + tt_bytes; }
/* the nodes this thread made since its last reclaim (term_reclaim) */
typedef struct { Term **v; size_t n, cap; } NodeLog;
static TLS NodeLog nodeLog;
static Term *t_alloc(void) {
  if (!t_free && (t_free = poolPop())) {}
  else if (!t_free) {
    int n = 65536;
    Term *blk = xmalloc(n * sizeof(Term)); ATOMIC_ADD(t_bytes, n * sizeof(Term));
    for (int i = 0; i < n - 1; i++) *(Term **)&blk[i] = &blk[i + 1];
    *(Term **)&blk[n - 1] = NULL;
    t_free = blk;
  }
  Term *r = t_free; t_free = *(Term **)r; return r;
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
  uint32_t i = h & (t->cap - 1);
  for (;;) {
    Term *x = t->a[i];
    if (!x) return NULL;
    if (x->hash == h && eqNode(n, x)) return x;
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
  /* EXPOUND_OVERLAP: a worker reads none of the environment tier (the main thread frees it at
     its modules' ends); it makes its own node instead */
  if (g >= 1 && !(g_worker && g_overlap) && (r = tt_find(&envT, h, n))) return r;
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

static Term *mk(Term *key) {
  uint32_t h = hashNode(key);
  Term *r = findNode(h, key);
  if (r) { g_found++; return r; }
  if (idNext == idEnd) idBlock();
  Term *t = t_alloc();
  if (nodeLog.n == nodeLog.cap) { nodeLog.cap = nodeLog.cap ? 2 * nodeLog.cap : 1 << 16; nodeLog.v = xrealloc(nodeLog.v, nodeLog.cap * sizeof(Term *)); }
  nodeLog.v[nodeLog.n++] = t;
  t->id = (uint32_t)idNext++; t->hash = h; t->kind = key->kind; t->gen = 0; t->pad = 0; t->x = key->x; t->ty = NULL;
  if (key->kind == K_LIT) mpz_init_set(t->u.n, key->u.n);
  else t->u = key->u;
  t->fvs = computeFvs(t);
  t->lp = computeLp(t);
  g_built++; cfg.declNodes++;
  tt_insert(&tempT, t);
  return t;
}
static Term *lookupKey(Term *key) { return findNode(hashNode(key), key); }

Term *mkSort(Level *l) { Term k; k.kind = K_SORT; k.x = 0; k.u.l = l; return mk(&k); }
Term *mkConst(int c, LevelList *ls) { Term k; k.kind = K_CONST; k.x = c; k.u.ls = ls; return mk(&k); }
Term *mkConstL(int c, Level **ls, int n) { return mkConst(c, ll_intern(ls, n)); }
/* A new number must not be free in the variable's own type: the kernel replay names variables by their numbers (Sem_Cert.var_name) and could not
   close it. Only a renamed binder's may be, which it knows by the number (a renamed variable whose type names the outer one). Numbers are chosen by
   the height of the body (loader.c, conv1), above the free variables (implProj), by a counter (freshId), and by renameId; src/scan.c looks for
   the rest of the rule, one number at two types under one binder */
Term *mkVar(int32_t i, Term *ty, Term *val) {
  if (i > RENAME_TOP && fvs_member(i, ty->fvs)) err("a new variable has the number of one in its own type");
  Term k; k.kind = K_VAR; k.x = i; k.u.c.a = ty; k.u.c.b = val; return mk(&k);
}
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

/* into the permanent table, with what it refers to; a type kept only if it is permanent */
void promote(Term *t) {
  if (isPerm(t)) return;
  if (g_worker) fatal("promote in a worker");
  t->gen = 2;
  tt_insert(&permT, t);
  Term *cs[2]; int n = children(t, cs);
  for (int i = 0; i < n; i++) promote(cs[i]);
  if (t->ty && !isPerm(t->ty)) t->ty = NULL;
}
/* into the generation of the environment caches */
void promoteEnv(Term *t) {
  if (isEnv(t)) return;
  if (g_worker) fatal("promoteEnv in a worker");
  t->gen = 1;
  tt_insert(&envT, t);
  Term *cs[2]; int n = children(t, cs);
  for (int i = 0; i < n; i++) promoteEnv(cs[i]);
  if (t->ty && !isEnv(t->ty)) t->ty = NULL;
}

void term_init(void) {
  tt_init(&permT, 65536); tt_init(&envT, 65536); tt_init(&tempT, 65536);
}
void term_threadInit(void) { tt_init(&tempT, 65536); }

/* The nodes below the permanent tier freed. Dropping a tier drops its table and caches but frees
   no node: within a module a dropped node may still be referred to (by facts, by the file's
   conversions). At a module's end with EXPOUND_DERIVATION_FORGET nothing is left that refers to them:
   the facts, the caches of both tiers and the file are gone, a permanent node's type slot holds
   permanent types only (clearEnvGen), and a permanent node's children are permanent (promote).
   The caller makes sure of that; the nodes made since the last reclaim that are not permanent go
   back to the pool, their ids not reused. withEnv: the environment tier's too (its caches were
   cleared); a worker has none */
size_t worker_bytes(void) { return (size_t)(g_my_bytes > 0 ? g_my_bytes : 0) + nodeLog.n * sizeof(Term) + tempT.cap * sizeof(Term *); }
size_t term_reclaim(bool withEnv) {
  tt_free(&tempT); tt_init(&tempT, 65536);
  if (withEnv) { tt_free(&envT); tt_init(&envT, 65536); }
  size_t freed = 0, cN = 0, j = 0; Term *cHead = NULL;
  /* one pass: a node's generation read before it is freed (a freed node's words are the free
     list's and the pool's links); the environment's nodes kept are logged again for a later
     reclaim */
  for (size_t k = 0; k < nodeLog.n; k++) {
    Term *t = nodeLog.v[k];
    if (t->gen == 2) continue;
    if (t->gen == 1 && !withEnv) { nodeLog.v[j++] = t; continue; }
    if (t->kind == K_LIT) mpz_clear(t->u.n);
    /* into a chunk; a full chunk to the shared pool */
    *(Term **)t = cHead; cHead = t; freed++;
    if (++cN == POOL_CHUNK) { poolPush(cHead); cHead = NULL; cN = 0; }
  }
  while (cHead) { Term *t = cHead; cHead = *(Term **)t; *(Term **)t = t_free; t_free = t; }
  nodeLog.n = j;
  if (g_worker) {
    /* the rest of its block of ids: not its own once the counter starts again */
    idNext = idEnd = 0;
    while (f_blocks) { FvBlk *b = f_blocks; f_blocks = b->next; ATOMIC_SUB(f_bytes, b->size); g_my_bytes -= (long)b->size; free(b); }
    f_cur = f_end = NULL;
  }
  if (nodeLog.cap > (1u << 24) && nodeLog.n < (1u << 20)) { nodeLog.cap = 1u << 20; nodeLog.v = xrealloc(nodeLog.v, nodeLog.cap * sizeof(Term *)); }
  return freed;
}

/* dropped tables: their nodes are not freed (a dropped node may still be referred to, as in the
   SML version, where only sharing is lost) */
/* the proof tier's table dropped: its nodes are never freed, so this saves only the table, and
   a term made again gets a new id (its facts are then made and written again). With
   cfg.keepTerms the table stays and the nodes are found; only the caches are dropped */
void clearTemp(void) { if (cfg.keepTerms) return; tt_free(&tempT); tt_init(&tempT, 65536); }
/* the permanent nodes given a type that is not permanent (tc.c, placeTy: the main thread only),
   so that clearEnvGen resets those and does not go through the whole permanent table, which grew
   with the chain and took most of the main thread's time between small modules.
   EXPOUND_ENVGEN_CHECK=1: the whole table is gone through after all, and one missed is fatal */
static Term **tyLog = NULL; static size_t tyLogN = 0, tyLogCap = 0;
void term_logPermTy(Term *t) {
  if (tyLogN == tyLogCap) { tyLogCap = tyLogCap ? 2 * tyLogCap : 65536; tyLog = xrealloc(tyLog, tyLogCap * sizeof(Term *)); }
  tyLog[tyLogN++] = t;
}
void clearEnvGen(void) {
  tt_free(&envT); tt_init(&envT, 65536);
  for (size_t k = 0; k < tyLogN; k++) { Term *t = tyLog[k]; if (t->ty && !isPerm(t->ty)) t->ty = NULL; }
  tyLogN = 0;
  if (tyLogCap > (1u << 22)) { tyLogCap = 65536; tyLog = xrealloc(tyLog, tyLogCap * sizeof(Term *)); }
  static int check = -1; if (check < 0) { const char *e = getenv("EXPOUND_ENVGEN_CHECK"); check = e && strcmp(e, "1") == 0; }
  if (check)
    for (uint32_t i = 0; i < permT.cap; i++) {
      Term *t = permT.a[i];
      if (t && t->ty && !isPerm(t->ty)) fatal("clearEnvGen: node %u has a type that is not permanent, not logged", t->id);
    }
}
uint64_t envGenCount(void) { return envT.cnt; }
uint64_t tempCount(void) { return tempT.cnt; }
uint64_t permCount(void) { return permT.cnt; }
void reclaim(void) {}
/* the share of the node ids, or of the fresh variables, that is used */
double term_idsUsed(void) {
  double a = (double)__atomic_load_n(&counter, __ATOMIC_RELAXED) / UINT32_MAX;
  double b = (double)__atomic_load_n(&freshCounter, __ATOMIC_RELAXED) / RENAME_TOP;
  return a > b ? a : b;
}
/* both counters from the start again. The caller (checker_idsAgain) makes sure that no proof is
   under way and that every node left is permanent: what a worker still has is freed before its
   next proof (workerFree), and no table keyed by ids has an entry of a freed node */
void term_idsAgain(void) {
  if (nodeLog.n) fatal("ids started again with %zu nodes left", nodeLog.n);
  if (!idTaken) { idTaken = xmalloc((1u << 20) / 8); freshTaken = xmalloc((1u << 20) / 8); }
  memset(idTaken, 0, (1u << 20) / 8); memset(freshTaken, 0, (1u << 20) / 8);
  idTaken[0] = 1;   /* node 0, the derivation's dummy */
  for (uint32_t i = 0; i < permT.cap; i++) {
    Term *t = permT.a[i]; if (!t) continue;
    uint32_t k = t->id / ID_BLOCK; idTaken[k >> 3] |= (uint8_t)(1 << (k & 7));
    if (t->kind == K_VAR && t->x < 0 && t->x > RENAME_TOP) { k = (uint32_t)(-(int64_t)t->x) / ID_BLOCK; freshTaken[k >> 3] |= (uint8_t)(1 << (k & 7)); }
  }
  long n = 0, m = 0;
  for (uint32_t k = 0; k < (1u << 20) / 8; k++) { n += __builtin_popcount(idTaken[k]); m += __builtin_popcount(freshTaken[k]); }
  printf("[ids] started again after %llu node ids and %ld fresh variables; %ld and %ld blocks of %d stay in use\n",
         (unsigned long long)counter, -(long)freshCounter, n, m, ID_BLOCK);
  counter = 0; idNext = idEnd = 0; freshCounter = 0;
}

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
  if (derivation_on && x != t && (x->kind == K_APP || x->kind == K_LAM || x->kind == K_LET || x->kind == K_PROJ)
      && derivation_hasOrigin(t))
    derivation_levelOrigin(x, t);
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
static Term *il_go(InstCtx *c, Term *t);
static Term *il_go1(InstCtx *c, Term *t) {
  tick();
  switch (t->kind) {
    case K_SORT: return mkSort(lv_inst(c->s, c->n, t->u.l));
    case K_CONST: {
      LevelList *ls = t->u.ls;
      Level **v = salloc((ls->n ? ls->n : 1) * sizeof(Level *));
      for (int i = 0; i < ls->n; i++) v[i] = lv_inst(c->s, c->n, ls->l[i]);
      return mkConstL(t->x, v, ls->n);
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
  if (!t->lp) return t;
  uint64_t r;
  if (im_find(&c->memo, t->id, &r)) return (Term *)(uintptr_t)r;
  Term *x = il_go1(c, t);
  im_insert(&c->memo, t->id, (uint64_t)(uintptr_t)x);
  if (derivation_on && x != t && (x->kind == K_APP || x->kind == K_LAM || x->kind == K_LET || x->kind == K_PROJ))
    derivation_levelOrigin(x, t);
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
