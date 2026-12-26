/* The environment, whnf, type inference and definitional equality (tc.sml), one to one. */
#include "expounder.h"

static IMap env;              /* name -> CDecl* */
static IMap inspects;         /* def -> inspected parameter (k >= 0) or ~(k+1) */
IMap tc_classes;
static IMap classProjs;
const int abbrevHeight = 1000000000;

CDecl *lookup(int c) { uint64_t v; return im_find(&env, (uint64_t)c, &v) ? (CDecl *)(uintptr_t)v : NULL; }
CDecl *declOf(int c) { CDecl *d = lookup(c); if (!d) raise_unknown(c); return d; }

static int recKind(int k) { return -(k + 1); }

/* ---- classifyDef ---- */
typedef struct { Term **vs; int n; } Peel;
static int cd_index(Peel *p, Term *e) { for (int k = 0; k < p->n; k++) if (p->vs[k] == e) return k; return -1; }
#define NONE_I INT32_MIN
static int cd_toRec(int e) { return e >= 0 ? recKind(e) : e; }
static int cd_shape(Peel *p, Term *t);
static int cd_recOn(Peel *p, Spine *s, int k) {
  if (s->n <= k) return NONE_I;
  Term *a = s->args[k];
  int j = cd_index(p, a);
  if (j >= 0) return recKind(j);
  int r = cd_shape(p, a);
  return r == NONE_I ? NONE_I : cd_toRec(r);
}
static int cd_shape(Peel *p, Term *t) {
  Spine s = spine(t);
  Term *h = s.h;
  if (h->kind == K_PROJ) {
    int j = cd_index(p, h->u.pj.e);
    if (j >= 0) return im_find(&tc_classes, (uint64_t)h->u.pj.s, NULL) ? NONE_I : j;
    int r = cd_shape(p, h->u.pj.e);
    return r == NONE_I ? NONE_I : cd_toRec(r);
  }
  if (h->kind == K_CONST) {
    CDecl *d = lookup(h->x);
    if (!d) return NONE_I;
    if (d->kind == C_REC) return cd_recOn(p, &s, d->np + d->nmot + d->nmin + d->ni);
    if (d->kind == C_DEF) {
      uint64_t ev;
      if (!im_find(&inspects, (uint64_t)h->x, &ev)) return NONE_I;
      int e = (int)(int64_t)ev;
      if (e >= 0) {
        if (s.n <= e) return NONE_I;
        Term *a = s.args[e];
        int j = cd_index(p, a);
        if (j >= 0) return j;
        int r = cd_shape(p, a);
        return r == NONE_I ? NONE_I : cd_toRec(r);
      }
      return cd_recOn(p, &s, -e - 1);
    }
    return NONE_I;
  }
  return NONE_I;
}
static void classifyDef(int c, Term *value) {
  size_t m = smark();
  Peel p; int n = 0; Term *t = value;
  while (t->kind == K_LAM) { n++; t = t->u.c.b; }
  p.vs = salloc((n ? n : 1) * sizeof(Term *)); p.n = n;
  t = value; for (int k = 0; k < n; k++) { p.vs[k] = t->u.c.a; t = t->u.c.b; }
  Term *body = t;
  int e = cd_shape(&p, body);
  if (e != NONE_I) im_update(&inspects, (uint64_t)c, (uint64_t)(int64_t)e);
  Term *h = headOf(body);
  if (h->kind == K_PROJ) {
    int j = cd_index(&p, h->u.pj.e);
    if (j >= 0 && im_find(&tc_classes, (uint64_t)h->u.pj.s, NULL)) im_update(&classProjs, (uint64_t)c, (uint64_t)j);
  }
  srelease(m);
}
/* the environment's order (CDecl.seq): the main thread adds the declarations */
static long g_declSeq;
long declSeqNext(void) { return g_declSeq + 1; }
void addDecl(int c, CDecl *d) {
  /* its place in the order, kept by a declaration that replaces an earlier one of the same name
     (a recursor's, registered before its rules are checked) */
  CDecl *old = lookup(c);
  if (d->seq == 0) d->seq = old && old->seq ? old->seq : ++g_declSeq;
  im_update(&env, (uint64_t)c, (uint64_t)(uintptr_t)d);
  if (d->kind == C_DEF) classifyDef(c, d->value);
  stage_added(c, d);
}

static int nNat, nZero, nSucc, nTrue, nFalse, nQuotMk;
static int nAdd, nSub, nMul, nDiv, nMod, nGcd, nPow, nLand, nLor, nXor, nShl, nShr, nBeq, nBle;
static int nOpBle, nOpBeq, nBleEq, nBeqEq;
static Term *natConst = NULL;
static Term *natTy(void) { if (!natConst) { natConst = mkConst(nNat, ll_empty); promote(natConst); } return natConst; }

/* ---- caches ---- */
/* the environment tier (E) is the main thread's: workers read it, never add to it (they check
   proofs, whose caches are of the proof tier); the proof tier (C, tyTmp) is each thread's own */
static IMap whnfE, whnfCoreE, whnfCoreKE, defeqE, unfoldE, ufE;
static TLS IMap tyTmp, whnfC, whnfCoreC, whnfCoreKC, defeqC, unfoldC, ufC, localsC;
/* whnfCore with cheap projections (Lean's whnf_core(e, false, true)), as conversion uses it first:
   a projection reduces only when its structure's whnfCore is a constructor. Its own caches. */
static TLS bool cheapProj = false;
static TLS int ownBusy = 0;
static void cycReset(void); static void recDepthReset(void);
void tc_declReset(void) { extern void tc_hintReset(void); tc_hintReset(); cheapProj = false; ownBusy = 0; cycReset(); recDepthReset(); }   /* a timeout's longjmp may leave them set */
/* proj facts from the structure value's non-zeroness, not the constructor arguments' memberships */
static int projNzOn(void) { static int e = -1; if (e < 0) { const char *c = getenv("EXPOUND_PROJ_NZ"); e = c ? atoi(c) != 0 : 1; } return e; }
static int cheapOn(void) { static int e = -1; if (e < 0) { const char *c = getenv("EXPOUND_CHEAP_PROJ"); e = c ? atoi(c) != 0 : 1; } return e; }
static KMap instE; static TLS KMap instC;
typedef struct { const char *name; uint64_t h, m; } Counter;
static TLS Counter cWhnf = {"whnf"}, cWhnfCore = {"whnf_core"}, cDefeq = {"defeq"}, cInst = {"instantiate"},
               cUnfold = {"unfold (level instance of a value)"}, cTy = {"type slot (infer)"};
/* EXPOUND_UNFOLDS: steps per constant (delta, iota), the most frequent reported at the end */
static int traceOn = -1; static uint64_t traceCount; static IMap traceDelta, traceIota;
static void ppTerm(Term *t, int d) {
  if (d <= 0) { printf("_"); return; }
  switch (t->kind) {
    case K_CONST: printf("%s", name_str(t->x)); break;
    case K_VAR: printf("x%d", t->x); break;
    case K_LIT: gmp_printf("%Zd", t->u.n); break;
    case K_SORT: printf("Sort"); break;
    case K_APP: printf("("); ppTerm(t->u.c.a, d - 1); printf(" "); ppTerm(t->u.c.b, d - 1); printf(")"); break;
    case K_LAM: printf("(fun x%d => ", t->u.c.a->x); ppTerm(t->u.c.b, d - 1); printf(")"); break;
    case K_PI: printf("(Pi x%d, ", t->u.c.a->x); ppTerm(t->u.c.b, d - 1); printf(")"); break;
    case K_PROJ: printf("%s.%d(", name_str(t->u.pj.s), t->x); ppTerm(t->u.pj.e, d - 1); printf(")"); break;
    default: printf("?");
  }
}
static void ppDiff(Term *t, Term *s, int d) {
  if (t == s) { printf("(same)"); return; }
  if (d > 0 && t->kind == s->kind && t->kind != K_CONST && t->kind != K_LIT && t->kind != K_SORT && t->kind != K_VAR) {
    if (t->kind == K_PROJ) { if (t->x == s->x) { ppDiff(t->u.pj.e, s->u.pj.e, d - 1); return; } }
    else if (t->u.c.a != s->u.c.a) { printf("<%d:a>", t->kind); ppDiff(t->u.c.a, s->u.c.a, d - 1); return; }
    else { printf("<%d:b>", t->kind); ppDiff(t->u.c.b, s->u.c.b, d - 1); return; }
  }
  printf("\n        L: "); ppTerm(t, 8); printf("\n        R: "); ppTerm(s, 8);
}
static int traceAt = -2; static Term *traceL, *traceR; static const char *traceWhy;
static void traceTerm(int c, uint64_t n, Term *t) {
  if (traceAt == -2) { const char *a = getenv("EXPOUND_UNFOLDS_SHOW"); traceAt = a ? atoi(a) : -1; }
  static int only = -2; if (only == -2) { const char *o = getenv("EXPOUND_UNFOLDS_OF"); only = o ? name_intern(o) : -1; }
  if (only >= 0 && c == only) {
    static long stopAt = -2; if (stopAt == -2) { const char *a = getenv("EXPOUND_UNFOLDS_STOP"); stopAt = a ? atol(a) : -1; }
    if (stopAt > 0 && n == (uint64_t)stopAt) { fflush(stdout); __builtin_trap(); }   /* for a debugger's backtrace */
    printf("  [trace] %s #%llu id %llu L %llu: ", name_str(c), (unsigned long long)n, (unsigned long long)t->id, (unsigned long long)(traceL ? traceL->id : 0)); ppTerm(t, 6); printf("\n");
    if (traceWhy) { printf("    by %s: ", traceWhy); if (traceL) ppTerm(traceL, 7); printf("\n      =?= "); if (traceR) ppTerm(traceR, 7); printf("\n");
      if (traceL && traceR) { printf("      diff: "); ppDiff(traceL, traceR, 200); printf("\n"); } }
  }
  if (traceAt > 0 && n == (uint64_t)traceAt) { printf("  [trace] %s #%llu: ", name_str(c), (unsigned long long)n); ppTerm(t, 14); printf("\n"); }
}
static void traceStep(IMap *m, int c) {
  if (traceOn < 0) { traceOn = getenv("EXPOUND_UNFOLDS") != NULL; if (traceOn) { im_init(&traceDelta, 1024); im_init(&traceIota, 1024); } }
  if (!traceOn) return;
  uint64_t v = 0; if (im_find(m, (uint64_t)c, &v)) im_update(m, (uint64_t)c, v + 1); else im_insert(m, (uint64_t)c, 1);
  traceCount = v + 1;
}
static void traceReport(const char *what, IMap *m) {
  int top = getenv("EXPOUND_UNFOLDS_ALL") ? 1 << 30 : 25;
  for (int r = 0; r < top; r++) {
    uint64_t best = 0, bk = 0;
    for (uint32_t i = 0; i < m->cap; i++) if (m->k[i] != ~0ULL && m->v[i] > best) { best = m->v[i]; bk = m->k[i]; }
    if (!best) break;
    printf("  %s %llu %s\n", what, (unsigned long long)best, name_str((int)bk));
    im_update(m, bk, 0);
  }
}
void stats_report(void) {
  if (traceOn > 0) {
    /* the constant of EXPOUND_UNFOLDS_OF first, whether or not among the most frequent */
    const char *o = getenv("EXPOUND_UNFOLDS_OF");
    if (o) {
      uint64_t d = 0, i = 0; int c = name_intern(o);
      im_find(&traceDelta, (uint64_t)c, &d); im_find(&traceIota, (uint64_t)c, &i);
      printf("  %s: delta %llu, iota %llu\n", o, (unsigned long long)d, (unsigned long long)i);
    }
    traceReport("delta", &traceDelta); traceReport("iota", &traceIota);
  }
  Counter *all[] = {&cWhnf, &cWhnfCore, &cDefeq, &cInst, &cUnfold, &cTy};
  for (int i = 0; i < 6; i++) {
    uint64_t t = all[i]->h + all[i]->m;
    if (t) printf("  cache %s: %llu hits / %llu lookups (%llu%%)\n", all[i]->name, (unsigned long long)all[i]->h,
                  (unsigned long long)t, (unsigned long long)(100 * all[i]->h / t));
  }
}
/* a worker does not read the environment tier's caches of reductions and conversions: their facts
   are the main thread's (it reads instE, substitutions, which have none) */
static bool tfind(IMap *e, IMap *tm, uint64_t k, Term **r) {
  uint64_t v;
  if ((!g_worker && im_find(e, k, &v)) || im_find(tm, k, &v)) { *r = (Term *)(uintptr_t)v; return true; }
  return false;
}
static bool envMode(bool keyEnv) { return keyEnv && !cfg.inProof; }
static void tstore(IMap *e, IMap *tm, bool keyEnv, uint64_t k, Term *r) {
  if (envMode(keyEnv)) { promoteEnv(r); im_insert(e, k, (uint64_t)(uintptr_t)r); }
  else im_insert(tm, k, (uint64_t)(uintptr_t)r);
}
void clearCaches(void) {
  im_clear(&whnfC); im_clear(&whnfCoreC); im_clear(&whnfCoreKC); im_clear(&defeqC); im_clear(&unfoldC); km_clear(&instC);
  im_clear(&localsC); im_clear(&ufC); im_clear(&tyTmp);
  { extern void tc_propForget(void); tc_propForget(); }
  { extern void tc_constTypeForget(void); tc_constTypeForget(); }
}
uint64_t cacheEntries(void) {
  return whnfC.cnt + whnfCoreC.cnt + whnfCoreKC.cnt + defeqC.cnt + unfoldC.cnt + instC.cnt + tyTmp.cnt + ufC.cnt;
}
/* EXPOUND_DERIVATION_FORGET: the facts end with the module; what the checker knows by them goes too */
bool g_derivation_forget = false;
void tc_forget(void) {
  g_derivation_forget = true;
  clearEnvCaches(); clearCaches(); im_clear(&ufE);
}
void clearEnvCaches(void) {
  im_clear(&whnfE); im_clear(&whnfCoreE); im_clear(&whnfCoreKE); im_clear(&defeqE); im_clear(&unfoldE); km_clear(&instE);
  { extern void tc_constTypeForget(void); tc_constTypeForget(); }
  im_clear(&ufE); im_clear(&ufC);
  clearEnvGen();
}
uint64_t envEntries(void) { return whnfE.cnt + whnfCoreE.cnt + whnfCoreKE.cnt + defeqE.cnt + unfoldE.cnt + instE.cnt + ufE.cnt; }

static uint32_t repE(uint32_t x) { uint64_t p; while (im_find(&ufE, x, &p)) x = (uint32_t)p; return x; }
/* the representative, with path compression in ufC as tc.sml's repAll: on the way back from the
   representative r, a ufC link x -> p whose p now links to r directly is replaced by x -> r, its
   fact by the composite (derivation_compress); innermost links first, as the SML recursion does */
static TLS uint32_t *ra_x, *ra_p; static TLS size_t ra_cap;
static uint32_t repAll(uint32_t x) {
  uint64_t p; size_t n = 0;
  for (;;) {
    if (!g_worker && im_find(&ufE, x, &p)) { x = (uint32_t)p; continue; }
    if (im_find(&ufC, x, &p)) {
      if (n == ra_cap) {
        ra_cap = ra_cap ? 2 * ra_cap : 256;
        ra_x = xrealloc(ra_x, ra_cap * sizeof *ra_x); ra_p = xrealloc(ra_p, ra_cap * sizeof *ra_p);
      }
      ra_x[n] = x; ra_p[n] = (uint32_t)p; n++; x = (uint32_t)p; continue;
    }
    break;
  }
  uint32_t r = x;
  while (n > 0) {
    n--;
    uint32_t cx = ra_x[n], cp = ra_p[n];
    if (r != cp && im_find(&ufC, cp, &p) && (uint32_t)p == r) { derivation_compress(cx, cp); im_update(&ufC, cx, r); }
  }
  return r;
}
static bool ufParent(uint32_t x, uint32_t *p) {
  uint64_t v;
  if ((!g_worker && im_find(&ufE, x, &v)) || im_find(&ufC, x, &v)) { *p = (uint32_t)v; return true; }
  return false;
}

/* a worker's own tier: made at its start, emptied at each module's (its facts are new then) */
void tc_threadInit(void) {
  IMap *ms[] = {&tyTmp, &whnfC, &whnfCoreC, &whnfCoreKC, &defeqC, &unfoldC, &ufC, &localsC};
  for (int i = 0; i < 8; i++) im_init(ms[i], 4096);
  km_init(&instC, 4096);
}
void tc_mainPrepare(void) { natTy(); }   /* what a worker would otherwise promote */
void tc_workerReset(void) {
  clearCaches(); im_clear(&ufC);
  extern void tc_inferForget(void); tc_inferForget();
}
void tc_init(void) {
  im_init(&env, 65536); im_init(&inspects, 4096); im_init(&tc_classes, 4096); im_init(&classProjs, 4096);
  im_share(&env); im_share(&inspects); im_share(&tc_classes); im_share(&classProjs);
  IMap *ms[] = {&whnfE, &whnfCoreE, &whnfCoreKE, &defeqE, &unfoldE, &tyTmp, &whnfC, &whnfCoreC, &whnfCoreKC, &defeqC, &unfoldC, &ufE, &ufC, &localsC};
  for (int i = 0; i < 14; i++) im_init(ms[i], 4096);
  km_init(&instC, 4096); km_init(&instE, 4096);
  nNat = name_intern("Nat"); nZero = name_intern("Nat.zero"); nSucc = name_intern("Nat.succ");
  nTrue = name_intern("Bool.true"); nFalse = name_intern("Bool.false"); nQuotMk = name_intern("Quot.mk");
  nAdd = name_intern("Nat.add"); nSub = name_intern("Nat.sub"); nMul = name_intern("Nat.mul"); nDiv = name_intern("Nat.div");
  nMod = name_intern("Nat.mod"); nGcd = name_intern("Nat.gcd"); nPow = name_intern("Nat.pow"); nLand = name_intern("Nat.land");
  nLor = name_intern("Nat.lor"); nXor = name_intern("Nat.xor"); nShl = name_intern("Nat.shiftLeft"); nShr = name_intern("Nat.shiftRight");
  nBeq = name_intern("Nat.beq"); nBle = name_intern("Nat.ble");
  nOpBle = name_intern("ImplAux.NatOp.ble"); nOpBeq = name_intern("ImplAux.NatOp.beq");
  nBleEq = name_intern("ImplAux.NatOp.ble_eq"); nBeqEq = name_intern("ImplAux.NatOp.beq_eq");
}

/* b[v := a], cached by (b, v, a) */
Term *inst1(Term *b, Term *v, Term *a) {
  int32_t i = varId(v);
  if (!fvs_member(i, b->fvs)) return b;
  uint64_t k1 = pair_key(b->id, (uint32_t)i), k2 = a->id, rv;
  /* with EXPOUND_OVERLAP a worker reads none of the environment tier: its nodes are freed at
     the end of the module the main thread is on */
  if ((!(g_worker && g_overlap) && km_find(&instE, k1, k2, &rv)) || km_find(&instC, k1, k2, &rv)) { cInst.h++; return (Term *)(uintptr_t)rv; }
  cInst.m++;
  SigmaE s = { i, a };
  Term *r = substMany(&s, 1, b);
  if (envMode(isEnv(b) && isEnv(a))) { promoteEnv(r); km_insert(&instE, k1, k2, (uint64_t)(uintptr_t)r); }
  else km_insert(&instC, k1, k2, (uint64_t)(uintptr_t)r);
  return r;
}


/* f applied to args, the lambdas of f taken by the arguments at once */
static Term *beta(Term *f, Term **args, int n) {
  if (f->kind == K_LAM && n == 1) return inst1(f->u.c.b, f->u.c.a, args[0]);
  size_t m = smark();
  int k = 0; Term *body = f;
  while (k < n && body->kind == K_LAM) { k++; body = body->u.c.b; }
  SigmaE *sig = salloc((k ? k : 1) * sizeof(SigmaE));
  Term *g = f;
  for (int j = 0; j < k; j++) { sig[k - 1 - j].i = varId(g->u.c.a); sig[k - 1 - j].t = args[j]; g = g->u.c.b; }
  Term *r = substMany(sig, k, body);
  r = mkApps(r, args + k, n - k);
  srelease(m);
  return r;
}

LSubst *levelSubst(const int *lps, int nlps, LevelList *ls) {
  if (nlps != ls->n) err("wrong number of universe levels");
  LSubst *s = salloc((nlps ? nlps : 1) * sizeof(LSubst));
  for (int i = 0; i < nlps; i++) { s[i].p = lps[i]; s[i].l = ls->l[i]; }
  return s;
}

/* the constructors and recursors of implemented types (definitions here, known by the rules
   ImplAux.Iota of the recursors): Lean's do not unfold, so a conversion that Lean accepts does not
   need it, and unfolding them compares encodings. EXPOUND_CTOR_STUCK=0: unfolded as other definitions.
   The implementations themselves (Impl.*, ImplAux.*) are checked with the unfolding. */
static IMap implCtors; static bool implCtorsInit = false;
TLS bool tc_implDecl = false;
static bool implStuck(Term *h) {
  static int on = -1; if (on < 0) { const char *e = getenv("EXPOUND_CTOR_STUCK"); on = e ? atoi(e) != 0 : 1; }
  uint64_t v;
  return on && implCtorsInit && !tc_implDecl && h->kind == K_CONST && im_find(&implCtors, (uint64_t)h->x, &v);
}
static Term *valueOf(Term *f) {
  if (f->kind != K_CONST) return NULL;
  CDecl *d = lookup(f->x);
  if (!d || d->kind != C_DEF) return NULL;
  Term *r;
  if (tfind(&unfoldE, &unfoldC, f->id, &r)) { cUnfold.h++; return r; }
  cUnfold.m++;
  size_t m = smark();
  LSubst *s = levelSubst(d->lps, d->nlps, f->u.ls);
  r = instLevels(s, d->nlps, d->value);
  srelease(m);
  tstore(&unfoldE, &unfoldC, isEnv(f), f->id, r);
  return r;
}

static bool deltaHeight(Term *t, int *h) {
  Term *x = headOf(t);
  if (x->kind != K_CONST) return false;
  CDecl *d = lookup(x->x);
  if (d && d->kind == C_DEF && !implStuck(x)) { *h = d->height; return true; }
  return false;
}

/* the free variables of a term that have no value, memo by nonce */
static Fvs *freeLocals(Term *t) {
  if (!t->fvs) return NULL;
  uint64_t v;
  if (im_find(&localsC, t->id, &v)) return (Fvs *)(uintptr_t)v;
  Fvs *r = NULL;
  switch (t->kind) {
    case K_VAR:
      if (!t->u.c.b) r = fvs_union(fvs_single(t->x), freeLocals(t->u.c.a));
      else { Fvs *a = freeLocals(t->u.c.a); r = fvs_union(a, freeLocals(t->u.c.b)); }
      break;
    case K_APP: { Fvs *a = freeLocals(t->u.c.a); r = fvs_union(a, freeLocals(t->u.c.b)); break; }
    case K_LAM: case K_PI: case K_LET: {
      Term *bv = t->u.c.a;
      Fvs *a = freeLocals(varTy(bv));
      Fvs *x = bv->u.c.b ? freeLocals(bv->u.c.b) : NULL;
      Fvs *b = freeLocals(t->u.c.b);
      r = fvs_union(fvs_union(a, x), fvs_remove(bv->x, b));
      break;
    }
    case K_PROJ: r = freeLocals(t->u.pj.e); break;
    default: break;
  }
  im_insert(&localsC, t->id, (uint64_t)(uintptr_t)r);
  return r;
}

bool stagesOn(void);
static Term *knownTy(Term *t) {
  uint64_t v;
  /* a worker's types of shared nodes are its own (tyTmp), the slot only read */
  if (g_worker && isEnv(t) && im_find(&tyTmp, t->id, &v)) return (Term *)(uintptr_t)v;
  /* with a derivation, not one that the main thread found in this module: it has checked every
     statement of the module, and the type can name a constant declared after the worker's proof */
  if (t->ty && g_worker && derivation_on && isEnv(t) && !(isPerm(t) && isPerm(t->ty))) return NULL;
  if (t->ty) return t->ty;
  if (isEnv(t) && im_find(&tyTmp, t->id, &v)) return (Term *)(uintptr_t)v;
  return NULL;
}
static void placeTy(Term *r, Term *u) {
  if (g_worker && isEnv(r)) im_update(&tyTmp, r->id, (uint64_t)(uintptr_t)u);
  else if (!isEnv(r)) r->ty = u;
  else if (cfg.inProof && u->gen < r->gen) im_insert(&tyTmp, r->id, (uint64_t)(uintptr_t)u);
  /* EXPOUND_OVERLAP: a permanent node's slot, which workers read, holds permanent types only
     while they run */
  else if (g_overlap && isPerm(r) && !isPerm(u) && par_active()) { promoteEnv(u); im_insert(&tyTmp, r->id, (uint64_t)(uintptr_t)u); }
  else { promoteEnv(u); if (isPerm(r) && !isPerm(u)) { extern void term_logPermTy(Term *); term_logPermTy(r); } r->ty = u; }
}
/* r was reached from t by reduction: a known type of t is passed on */
static void tyDerivation(Term *t, Term *u);
static void inheritTy(Term *t, Term *r) {
  if (t == r || !cfg.inheritTypes) return;
  if (knownTy(r)) return;
  Term *u = knownTy(t);
  if (!u) return;
  /* the stage model: a type's own type can be a larger sort than its structure gives (the instance of
     a variable's type at a smaller one): r's sort is inferred, the least */
  if (stagesOn()) {
    Term *q = u; while (q->kind == K_PI) q = q->u.c.b;
    if (q->kind == K_SORT && !lv_isZeroL(q->u.l)) return;
  }
  /* with a derivation, not when the reduction dropped a free variable of t: t's typing would
     rest on that variable's assumption, out of its scope where r is used; r's type is
     inferred instead */
  if (derivation_on && !fvs_subset(derivation_vars(t), derivation_vars(r))) return;
  if (derivation_on) {
    int p[2], i;
    /* t's type can be known without its fact: from an earlier module whose facts are gone
       (EXPOUND_DERIVATION_FORGET) */
    if (!derivation_tyKnown(t, &i)) { tyDerivation(t, u); if (!derivation_tyKnown(t, &i)) i = derivation_miss("type", t, u); }
    p[0] = i;
    p[1] = derivation_get(t, r);
    derivation_typing("conv", r, u, p, 2);
    /* a proof reached by reduction is marked, as tyDerivation marks one */
    if ((r->kind == K_APP || r->kind == K_LAM || r->kind == K_LET || r->kind == K_PROJ) && isProp(u))
      derivation_markProof(r);
  }
  placeTy(r, u);
}

static IVec betaMems(Term *f, Term **args, int n);

static Term *unfold(Term *t) {
  size_t m = smark();
  Spine s = spine(t);
  Term *v = implStuck(s.h) ? NULL : valueOf(s.h);
  Term *r = NULL;
  if (v) {
    traceStep(&traceDelta, s.h->x); if (traceOn > 0) traceTerm(s.h->x, traceCount, t);
    r = beta(v, s.args, s.n);
    /* the arguments' memberships, and the conversions of their types to the binders', once per
       node: a conversion's unfolding asks for them again, each asking for more (60x the unfolds
       of the check without a derivation) */
    if (derivation_on && !derivation_known(t, r)) { IVec p = betaMems(v, s.args, s.n); derivation_eq("delta", t, r, p.v, p.n, NULL, 0, NULL, 0); }
    inheritTy(t, r);
  }
  srelease(m);
  return r;
}

static CDecl *ctorInfo(Term *t) {
  if (t->kind != K_CONST) return NULL;
  CDecl *d = lookup(t->x);
  return d && d->kind == C_CTOR ? d : NULL;
}
static bool isCtorApp(Term *t) { return ctorInfo(headOf(t)) != NULL; }
/* structure-like: the inductive, its constructor and its number of fields */
static CDecl *structLike(int I, int *ctor, int *nf) {
  CDecl *d = lookup(I);
  if (!d) raise_unknown(I);
  if (d->kind == C_IND && d->ni == 0 && d->nctors == 1 && !d->isRec) {
    CDecl *c = lookup(d->ctors[0]);
    if (c && c->kind == C_CTOR) { *ctor = d->ctors[0]; *nf = c->nf; return d; }
    raise_unknown(d->ctors[0]);
  }
  return NULL;
}

/* Lean's cheap_beta_reduce */
static Term *cheapBetaReduce0(Term *e) {
  if (e->kind != K_APP) return e;
  size_t m = smark();
  Spine s = spine(e);
  Term *r = e;
  if (s.h->kind == K_LAM) {
    int k = 0; Term *b = s.h;
    while (b->kind == K_LAM && k < s.n) { k++; b = b->u.c.b; }
    bool any = false; Term *g = s.h;
    for (int j = 0; j < k; j++) { if (fvs_member(varId(g->u.c.a), b->fvs)) any = true; g = g->u.c.b; }
    if (!any) r = mkApps(b, s.args + k, s.n - k);
    else if (b->kind == K_VAR && !b->u.c.b) {
      /* the innermost binder with that id first */
      int found = -1; g = s.h;
      for (int j = 0; j < k; j++) { if (varId(g->u.c.a) == b->x) found = j; g = g->u.c.b; }
      if (found >= 0) r = mkApps(s.args[found], s.args + k, s.n - k);
    }
  }
  srelease(m);
  return r;
}
static Term *cheapBetaReduce(Term *e) {
  Term *r = cheapBetaReduce0(e);
  if (derivation_on && r != e) {
    size_t m = smark();
    Spine s = spine(e);
    IVec p = betaMems(s.h, s.args, s.n);
    derivation_eq("beta", e, r, p.v, p.n, NULL, 0, NULL, 0);
    srelease(m);
  }
  return r;
}

/* EXPOUND_LAZY_TY: the typing fact of an
   inferred type made only when tyFact asks for it. In Mathlib.LinearAlgebra.TensorProduct.Tower
   the eager facts are 99.7% unused (37M made for LinearMap.baseChange_add, 0.1M written). A
   proof is still marked when its type is inferred; a node without a typing fact is a proof if
   its type is a proposition (zeroProof, isProof) */
static int eagerTy(void) { static int e = -1; if (e < 0) e = getenv("EXPOUND_LAZY_TY") || getenv("EXPOUND_DERIVATION_INFER") ? 0 : 1; return e; }

/* ---------------- the type slot ---------------- */
static Term *infer(Term *t);
/* EXPOUND_DERIVATION_FORGET: the nodes whose types, kept from an earlier module, were inferred again in
   this one: each later lookup inferred them again (all of their subterms' with them: 100M type
   lookups for one declaration, 30x the check without a derivation). For the module */
static TLS IMap tyAgain; static TLS bool tyAgainInit = false;
Term *tyOf(Term *t) {
  /* EXPOUND_DERIVATION_FORGET: a type kept from an earlier module has no typing fact now; it is
     inferred again, so that the type and the fact made with it are the same term */
  uint64_t v;
  if (g_worker && isEnv(t)) {
    if (im_find(&tyTmp, t->id, &v)) { cTy.h++; return (Term *)(uintptr_t)v; }
    int i;
    if (t->ty && (!derivation_on || derivation_tyKnown(t, &i))) { cTy.h++; return t->ty; }
    cTy.m++;
    Term *u = infer(t);
    placeTy(t, u);
    return u;
  }
  if (t->ty) {
    int i;
    if (!g_derivation_forget || !derivation_on || derivation_tyKnown(t, &i)) { cTy.h++; return t->ty; }
    /* inferred again in this module already: the same type (its fact is made when asked for) */
    if (tyAgainInit && im_find(&tyAgain, t->id, NULL)) { cTy.h++; return t->ty; }
    t->ty = NULL;
  }
  if (isEnv(t) && im_find(&tyTmp, t->id, &v)) { cTy.h++; return (Term *)(uintptr_t)v; }
  cTy.m++;
  Term *u = infer(t);
  placeTy(t, u);
  if (g_derivation_forget && derivation_on && t->ty == u) {
    if (!tyAgainInit) { im_init(&tyAgain, 4096); tyAgainInit = true; }
    im_insert(&tyAgain, t->id, 1);
  }
  return u;
}
/* a constant's type at levels ls, by the constant and the (interned) level list: instantiating the
   levels rebuilds the type node by node, and a type not permanent is not kept in the constant's
   type slot, so this was a fifth of a check (sampled). Cleared with the caches, as the nodes it
   holds may be temporary */
static TLS KMap ctyC; static TLS bool ctyInit = false;
static void structSubForget(void);
void tc_constTypeForget(void) { if (ctyInit) km_clear(&ctyC); structSubForget(); }
Term *constType(int c, LevelList *ls) {
  if (!ctyInit) { km_init(&ctyC, 4096); ctyInit = true; }
  uint64_t v;
  if (km_find(&ctyC, (uint64_t)(uint32_t)c, (uint64_t)(uintptr_t)ls, &v)) return (Term *)(uintptr_t)v;
  CDecl *d = declOf(c);
  size_t m = smark();
  LSubst *s = levelSubst(d->lps, d->nlps, ls);
  Term *r = instLevels(s, d->nlps, d->ty);
  srelease(m);
  km_insert(&ctyC, (uint64_t)(uint32_t)c, (uint64_t)(uintptr_t)ls, (uint64_t)(uintptr_t)r);
  return r;
}
Level *sortOf(Term *t) {
  Term *w = whnf(t);
  if (w->kind == K_SORT) return w->u.l;
  char *s = term_str(4, t); Str b; str_init(&b); str_add(&b, "not a type: "); str_add(&b, s); free(s);
  char msg[4096]; snprintf(msg, sizeof msg, "%s", b.s); str_free(&b);
  err(msg);
}
static int inferFact(Term *x, bool stated);
static int eqFact(Term *a, Term *b);
static bool ownStep(Term *t, Term *u);
static bool hasRedex(Term *t);
static int inferOn(void) { static int e = -1; if (e < 0) e = getenv("EXPOUND_DERIVATION_INFER") ? 1 : 0; return e; }
/* set while an inductive type's or constructor's statement is recorded: its typing facts are
   structural (pi ..), which the replay's ind rule walks, not left to the replay's inference */
TLS int g_noInfer;
int tyFact(Term *x) {
  Term *u = tyOf(x);
  int i;
  if (derivation_tyKnown(x, &i)) {
    /* a typing of x with another (convertible) type than the one its user will name: x's type
       can be passed on by reduction (inheritTy) or kept apart for overlapping modules, while
       tyOf infers it anew; the fact converted to u (tyconv) */
    Term *r = derivation_tyOfFact(i);
    if (r && r != u) {
      int p[2]; p[0] = i; p[1] = eqFact(r, u);
      derivation_typing("tyconv", x, u, p, 2);
      derivation_tyKnown(x, &i);
    }
    return i;
  }
  if (inferOn() && !g_noInfer && !ownStep(x, u)) return inferFact(x, true);
  /* made when asked for (lazy typing facts), or the type is known from an earlier module,
     whose facts are gone */
  if (g_worker || g_derivation_forget || !eagerTy()) { tyDerivation(x, u); if (derivation_tyKnown(x, &i)) return i; }
  return derivation_miss("type", x, x);
}
static int whnfFact(Term *x) { Term *w = whnf(x); return derivation_get(x, w); }
static int eqFact(Term *a, Term *b) {
  int i;
  if (derivation_find(a, b, &i)) return i;
  defeq(a, b);
  return derivation_get(a, b);
}
/* per argument taken by f's binders: [a : A, dom == A] (the calls in the SML order) */
static IVec betaMems(Term *f, Term **args, int n) {
  IVec acc = {0};
  SigmaE *sig = salloc((n ? n : 1) * sizeof(SigmaE));
  int j = 0;
  while (j < n && (f->kind == K_LAM || f->kind == K_PI)) {
    Term *v = f->u.c.a, *a = args[j];
    Term *dom = substMany(sig + (n - j), j, varTy(v));
    Term *ta = tyOf(a);
    int e = subFact(ta, dom);
    int y = tyFact(a);
    iv_push(&acc, y); iv_push(&acc, e);
    sig[n - 1 - j].i = varId(v); sig[n - 1 - j].t = a;
    j++; f = f->u.c.b;
  }
  return acc;
}
static IVec constMems(Term *c, Term **args, int n) { return betaMems(tyOf(c), args, n); }
static void iv_cat(IVec *a, IVec b) { for (int k = 0; k < b.n; k++) iv_push(a, b.v[k]); }

static Term *projTypeAt(int s, int i, Term *e, Term *te, IVec *steps);
static Term *projTypeF(int s, int i, Term *e, IVec *steps) { return projTypeAt(s, i, e, tyOf(e), steps); }
Term *projType(int s, int i, Term *e) { return projTypeF(s, i, e, NULL); }

/* ---------------- the stage model (EXPOUND_STAGES=1) ----------------
   Sort l is a set of the stage l, and a larger one contains the smaller. A function type is in imax m n if its
   codomain does not depend on the variable (occurrences inside proofs, which are 0, do not count), else in
   imax (m+1) n. Where Lean asks for equal types (an argument, a value, a let) a subset is enough: subtypeT;
   each such use is a fact of the derivation (subFact: subSort, subPi, sub) in the place of the equation. The
   levels are those of the module read: a level solver has raised them where these rules need it. */
bool stagesOn(void) { static int e = -1; if (e < 0) { const char *s = getenv("EXPOUND_STAGES"); e = s && strcmp(s, "0") != 0; } return e; }
/* EXPOUND_STRICT=1, with the stages: the plain HOL model. Every function type A -> B is in imax (m+1) n, whether B depends on the
   variable or not; a structure is in the largest sort of its fields, without the stage model's conditions on them */
bool strictOn(void) { static int e = -1; if (e < 0) { const char *s = getenv("EXPOUND_STRICT"); e = stagesOn() && s && strcmp(s, "0") != 0; } return e; }
static bool occIn(IMap *seen, int32_t x, Term *t) {
  if (!fvs_member(x, t->fvs)) return false;
  if (t->kind == K_VAR) return true;
  if (im_find(seen, t->id, NULL)) return false;
  im_insert(seen, t->id, 1);
  if ((t->kind == K_APP || t->kind == K_LAM || t->kind == K_LET) && isProof(t)) return false;
  switch (t->kind) {
    case K_APP: return occIn(seen, x, t->u.c.a) || occIn(seen, x, t->u.c.b);
    case K_PROJ: return occIn(seen, x, t->u.pj.e);
    case K_LAM: case K_PI: case K_LET: {
      Term *w = t->u.c.a;
      return occIn(seen, x, w->u.c.a) || (w->u.c.b && occIn(seen, x, w->u.c.b)) || occIn(seen, x, t->u.c.b);
    }
    default: return true;
  }
}
bool tc_occurs(Term *v, Term *t) {
  if (!fvs_member(varId(v), t->fvs)) return false;
  IMap seen; im_init(&seen, 16); bool r = occIn(&seen, varId(v), t); im_free(&seen); return r;
}
/* inf, the type a term has, is a subset of the type exp it is used at */
/* Cardinal, Ordinal at a lower stage: a subset, by a theorem of the Isabelle side (rule subStage) */
static bool stageTySub(Term *a, Term *b) {
  return a->kind == K_CONST && b->kind == K_CONST && a->x == b->x && a != b && stage_isTy(a->x) && a->u.ls->n == 1 && b->u.ls->n == 1 && lv_leq(a->u.ls->l[0], b->u.ls->l[0]) && !lv_eq(a->u.ls->l[0], b->u.ls->l[0]);
}
/* Quotient (Sort (l+1)) Cardinal.isEquivalent, written out: Cardinal.{l}; other terms as they are */
static Term *cardOf(Term *t) {
  static int nC = -1, nQ, nQt; if (nC < 0) { nQ = name_intern("Quot"); nQt = name_intern("Quotient"); nC = name_intern("Cardinal"); }
  Spine s = spine(t);
  if (s.h->kind != K_CONST || (s.h->x != nQ && s.h->x != nQt) || s.n != 2 || !stage_isTy(nC)) return t;
  CDecl *d = lookup(nC); Term *A = whnf(s.args[0]);
  if (!d || d->nlps != 1 || A->kind != K_SORT || A->u.l->kind != L_SUCC) return t;
  Level *l = A->u.l->a; Term *c = mkConst(nC, ll_intern(&l, 1));
  return defeq(t, c) ? c : t;
}
typedef struct { Term **v; int n, cap; } TVec;
static void tv_push(TVec *v, Term *x) {
  if (v->n == v->cap) { int nc = v->cap ? 2 * v->cap : 16; Term **nv = salloc(nc * sizeof(Term *)); if (v->n) memcpy(nv, v->v, v->n * sizeof(Term *)); v->v = nv; v->cap = nc; }
  v->v[v->n++] = x;
}
/* a structure's type at smaller levels, a subset of it at larger ones: the same arguments, each field's type a subset
   of the other's (a sort field below a larger sort) with the fields before it the same; at least one not equal.
   Rule subStage with premises: the memberships of the arguments on either side, then the fields' facts, one
   variable each (aux). The value itself is the same tuple at both */
static TLS KMap ssubC; static TLS bool ssubInit = false;
static TLS uint64_t cycCuts;   /* conversions cut short so far (defeqCycle) */
static void structSubForget(void) { if (ssubInit) km_clear(&ssubC); }
static bool levelsEq(LevelList *a, LevelList *b);
static CDecl *structHead(Term *a, Term *b, Spine *xs, Spine *ys) {
  if (a == b || (a->kind != K_APP && a->kind != K_CONST) || (b->kind != K_APP && b->kind != K_CONST)) return NULL;
  Term *h = headOf(a), *g = headOf(b);
  if (h == g || h->kind != K_CONST || g->kind != K_CONST || h->x != g->x || levelsEq(h->u.ls, g->u.ls)) return NULL;
  CDecl *d = lookup(h->x);
  if (!d || d->kind != C_IND || d->nctors != 1 || d->ni != 0 || d->isRec) return NULL;
  *xs = spine(a); *ys = spine(b);
  return xs->n == d->np && ys->n == d->np ? d : NULL;
}
static bool structSub(Term *wi, Term *we, int *core) {
  size_t m = smark(); Spine xs, ys;
  CDecl *d = structHead(wi, we, &xs, &ys);
  if (!d) { srelease(m); return false; }
  if (!ssubInit) { km_init(&ssubC, 256); ssubInit = true; }
  uint64_t v, c0 = cycCuts; bool r = true, strict = false;
  if (km_find(&ssubC, wi->id, we->id, &v) && (!v || !core)) { srelease(m); return v != 0; }
  for (int j = 0; r && j < d->np; j++) r = defeq(xs.args[j], ys.args[j]);
  IVec F = {0}; TVec aux = {0};
  if (r) {
    Term *a = tyOf(mkConst(d->ctors[0], xs.h->u.ls)), *b = tyOf(mkConst(d->ctors[0], ys.h->u.ls));
    for (int j = 0; j < d->np; j++) { a = inst1(a->u.c.b, a->u.c.a, xs.args[j]); b = inst1(b->u.c.b, b->u.c.a, ys.args[j]); }
    while (r && a->kind == K_PI && b->kind == K_PI) {
      Term *A = varTy(a->u.c.a), *B = varTy(b->u.c.a);
      if (defeq(A, B)) { if (core) iv_push(&F, derivation_get(A, B)); }
      else if (subtypeT(A, B)) { strict = true; if (core) iv_push(&F, subFact(A, B)); }
      else { r = false; break; }
      Term *x = mkVar(freshId(), A, NULL); if (core) tv_push(&aux, x);
      a = inst1(a->u.c.b, a->u.c.a, x); b = inst1(b->u.c.b, b->u.c.a, x);
    }
    if (a->kind == K_PI || b->kind == K_PI) r = false;
  }
  r = r && strict;
  if (r && core) {
    IVec P = {0};
    iv_cat(&P, constMems(xs.h, xs.args, xs.n)); iv_cat(&P, constMems(ys.h, ys.args, ys.n)); iv_cat(&P, F);
    *core = derivation_sub("subStage", wi, we, P.v, P.n, aux.v, aux.n);
  }
  if (r || cycCuts == c0) km_insert(&ssubC, wi->id, we->id, r);   /* a failure below a cut is not kept */
  srelease(m);
  return r;
}
bool subtypeT(Term *inf, Term *exp) {
  if (!stagesOn()) return defeq(exp, inf);
  if (inf == exp) return true;
  Term *wi = whnfCore(inf), *we = whnfCore(exp);
  if (wi->kind == K_SORT && we->kind == K_SORT) return lv_leq(wi->u.l, we->u.l);
  if (wi->kind == K_PI && we->kind == K_PI) {
    if (!defeq(varTy(we->u.c.a), varTy(wi->u.c.a))) return false;
    Term *be = we->u.c.a == wi->u.c.a ? we->u.c.b : inst1(we->u.c.b, we->u.c.a, wi->u.c.a);
    return subtypeT(wi->u.c.b, be);
  }
  if (stageTySub(wi, we) || (wi->kind != we->kind && stageTySub(cardOf(wi), cardOf(we)))) return true;
  if (structSub(wi, we, NULL)) return true;
  if (defeq(exp, inf)) return true;
  /* a definition of a sort or function type on either side */
  Term *ui = whnf(inf), *ue = whnf(exp);
  if ((ui != wi || ue != we) && ((ui->kind == K_SORT && ue->kind == K_SORT) || (ui->kind == K_PI && ue->kind == K_PI))) return subtypeT(ui, ue);
  return false;
}
/* the fact for it: the equation exp == inf if there is one, else inf <= exp through both sides' normal forms */
int subFact(Term *inf, Term *exp) {
  if (!stagesOn()) return eqFact(exp, inf);
  int i;
  if (derivation_find(exp, inf, &i) || derivation_findSub(inf, exp, &i)) return i;
  Term *wi = whnfCore(inf), *we = whnfCore(exp);
  if (wi->kind != we->kind && (wi->kind == K_CONST || we->kind == K_CONST)) { Term *ci = cardOf(wi), *ce = cardOf(we); if (stageTySub(ci, ce)) { wi = ci; we = ce; } }
  bool st = stageTySub(wi, we);
  int sub1 = -1;
  bool ss = !st && structSub(wi, we, NULL);
  if (!st && !ss && !((wi->kind == K_SORT && we->kind == K_SORT) || (wi->kind == K_PI && we->kind == K_PI))) {
    Term *ui = whnf(inf), *ue = whnf(exp);
    if ((ui->kind == K_SORT && ue->kind == K_SORT && ui != ue) || (ui->kind == K_PI && ue->kind == K_PI && ui != ue)) {
      if (defeq(exp, inf)) return eqFact(exp, inf);
      wi = ui; we = ue;
    } else return eqFact(exp, inf);
  }
  if (wi == we) return eqFact(exp, inf);
  int core;
  if (st) core = derivation_sub("subStage", wi, we, NULL, 0, NULL, 0);
  else if (ss) { if (!structSub(wi, we, &sub1)) return eqFact(exp, inf); core = sub1; }
  else if (wi->kind == K_SORT) {
    if (lv_eq(wi->u.l, we->u.l)) return eqFact(exp, inf);
    /* a larger sort under a smaller one: an application made with a wrong level, so no fact (reported) */
    core = lv_leq(wi->u.l, we->u.l) ? derivation_sub("subSort", wi, we, NULL, 0, NULL, 0) : derivation_miss("subset", wi, we);
  } else {
    int p[2];
    p[0] = eqFact(varTy(we->u.c.a), varTy(wi->u.c.a));
    /* the variable both bodies are opened with: inf's, unless its number is free in either side */
    Term *x = wi->u.c.a, *bi = wi->u.c.b, *be = we->u.c.b;
    if (fvs_member(varId(x), wi->fvs) || (we->u.c.a != x && fvs_member(varId(x), we->fvs))) { x = mkVar(freshId(), varTy(wi->u.c.a), NULL); bi = inst1(bi, wi->u.c.a, x); }
    if (we->u.c.a != x) be = inst1(be, we->u.c.a, x);
    if (defeq(be, bi)) return eqFact(exp, inf);
    p[1] = subFact(bi, be);
    core = derivation_sub("subPi", wi, we, p, 2, &x, 1);
  }
  int q[3]; q[0] = derivation_get(inf, wi); q[1] = core; q[2] = derivation_get(exp, we);
  return derivation_sub("sub", inf, exp, q, 3, NULL, 0);
}

/* the same, an equation from the type found to the one expected (a declaration's value, a variable's) */
int subFactUp(Term *inf, Term *exp) {
  int i = subFact(inf, exp);
  return derivation_isSub(i) ? i : eqFact(inf, exp);
}

static Term *infer0(Term *t) {
  switch (t->kind) {
    case K_SORT: return mkSort(lv_succ(t->u.l));
    case K_CONST: return constType(t->x, t->u.ls);
    case K_VAR: return varTy(t);
    case K_APP: {
      Term *w = whnf(tyOf(t->u.c.a));
      if (w->kind == K_PI) return inst1(w->u.c.b, w->u.c.a, t->u.c.b);
      err("application of a non-function");
    }
    case K_LAM: {
      Term *tb = tyOf(t->u.c.b);
      return mkPi(t->u.c.a, cfg.cheapBeta ? cheapBetaReduce(tb) : tb);
    }
    case K_PI: {
      Level *a = sortOf(tyOf(varTy(t->u.c.a)));
      Level *b = sortOf(tyOf(t->u.c.b));
      return mkSort(lv_imax(stagesOn() && !lv_isZeroL(b) && (strictOn() || tc_occurs(t->u.c.a, t->u.c.b)) ? lv_succ(a) : a, b));
    }
    case K_LET: return inst1(tyOf(t->u.c.b), t->u.c.a, varVal(t->u.c.a));
    case K_LIT: return natTy();
    case K_PROJ: return projType(t->u.pj.s, t->x, t->u.pj.e);
  }
  return NULL;
}
/* EXPOUND_DERIVATION_INFER: the typings the replay infers itself, from the term's structure (most of a
   derivation's typing facts and the inferred types they state). A node's own step needs a
   derivation fact when it takes a conversion (a function type not a Pi as inferred, a domain
   that differs from the argument's type, a body type reduced, a sort not visible), and for the
   rules the replay does not infer (let, projections). A proof applied or abstracted that the
   derivation reads as 0 is inferred as 0 (zero_app, alam_zero): its proposition's sort is not
   needed, so the propositions inside a proof's spine are not stated; other proofs are not */
/* the type that t's structure gives with its parts' types as they are now; NULL: not told here.
   t's own type can be another, convertible, one: passed on by a reduction (inheritTy), or inferred
   when a part still had another type. The replay infers from the structure and has to be told */
static Term *structTy(Term *t) {
  switch (t->kind) {
    case K_CONST: return constType(t->x, t->u.ls);
    case K_APP: {
      Term *w = whnf(tyOf(t->u.c.a));
      return w->kind == K_PI ? inst1(w->u.c.b, w->u.c.a, t->u.c.b) : NULL;
    }
    case K_LAM: { Term *tb = tyOf(t->u.c.b); return mkPi(t->u.c.a, cfg.cheapBeta ? cheapBetaReduce(tb) : tb); }
    case K_LET: return inst1(tyOf(t->u.c.b), t->u.c.a, varVal(t->u.c.a));
    case K_PROJ: return projType(t->u.pj.s, t->x, t->u.pj.e);
    default: return NULL;
  }
}
static bool otherTy(Term *t, Term *u) {
  if (t->kind != K_CONST && t->kind != K_APP && t->kind != K_LAM) return false;
  Term *r = structTy(t);
  return r && r != u;
}
/* the plain HOL model's rule for an abstraction asks for its domain in a sort (premises D : X, X == Sort): with
   EXPOUND_STRICT a typing states them, and an inferred one goes through the domain; not for a proof whose body
   is read as 0 too */
static bool domNeeded(Term *t) {
  if (!strictOn()) return false;
  Term *b = t->u.c.b;
  return !(isProof(t) && b->kind != K_VAR);
}
static bool ownStep(Term *t, Term *u) {
  if (otherTy(t, u)) return true;
  bool proofKind = t->kind == K_APP || t->kind == K_LAM || t->kind == K_LET || t->kind == K_PROJ;
  if (proofKind && isProp(u)) {
    if (!((t->kind == K_APP || t->kind == K_LAM) && derivation_isZeroProof(t))) return true;
    /* applied: the function a proof too (a proof that is 0, a hypothesis, a theorem); a function
       into propositions that is not one (a recursor with a motive into Prop) leaves the result's
       sort to the derivation */
    if (t->kind == K_APP) {
      Term *f = t->u.c.a;
      if (!isProp(tyOf(f))) return true;
      if ((f->kind == K_APP || f->kind == K_LAM) && !derivation_isZeroProof(f)) return true;
      /* a hypothesis: its type's sort would be the replay's to infer, and the derivation has no
         facts for its type (a binder's type is checked where it is bound); the first step is a
         derivation fact, which carries the result type's sort */
      if (f->kind == K_LET || f->kind == K_PROJ || f->kind == K_VAR) return true;
      /* a constant whose declaration is not a proposition (a recursor at a level that makes its
         instance one): the model's value is not 0 */
      if (f->kind == K_CONST && (!lookup(f->x) || !isProp(lookup(f->x)->ty))) return true;
    }
    /* abstracted over a hypothesis that is its body (fun h => h), or a let or projection: the
       replay would infer the body's type for its sort, as for an applied hypothesis above */
    if (t->kind == K_LAM) {
      Term *b = t->u.c.b;
      if (b->kind == K_VAR || b->kind == K_LET || b->kind == K_PROJ) return true;
    }
  }
  switch (t->kind) {
    case K_SORT: case K_CONST: case K_LIT: return false;
    case K_VAR: return t->u.c.b && tyOf(t->u.c.b) != varTy(t);
    case K_APP: {
      Term *tf = tyOf(t->u.c.a), *w = whnf(tf);
      if (tf != w || w->kind != K_PI) return true;
      return varTy(w->u.c.a) != tyOf(t->u.c.b) || hasRedex(varTy(w->u.c.a));
    }
    case K_LAM: {
      Term *tb = tyOf(t->u.c.b);
      if (cfg.cheapBeta && cheapBetaReduce(tb) != tb) return true;
      if (!domNeeded(t)) return false;
      Term *td = tyOf(varTy(t->u.c.a));
      return whnf(td) != td;
    }
    case K_PI: {
      Term *td = tyOf(varTy(t->u.c.a)), *tb = tyOf(t->u.c.b);
      return whnf(td) != td || whnf(tb) != tb;
    }
    default: return true;
  }
}
/* whether a type has a beta redex: the replay's translation of a redex and the type it infers
   by substitution need not agree, so such a domain is left to a derivation fact. By node, for
   the module (cleared with the inferred typings) */
static TLS IMap redexM; static TLS bool redexInit = false;
static bool hasRedex(Term *t) {
  if (!redexInit) { im_init(&redexM, 4096); redexInit = true; }
  uint64_t v;
  if (im_find(&redexM, t->id, &v)) return v == 1;
  bool r = t->kind == K_APP && t->u.c.a->kind == K_LAM;
  Term *cs[2]; int n = children(t, cs);
  for (int k = 0; k < n && !r; k++) r = hasRedex(cs[k]);
  im_update(&redexM, t->id, r ? 1 : 2);
  return r;
}
/* the subterms whose typings an inferred typing rests on */
static int tyChildren(Term *t, Term *cs[2]) {
  switch (t->kind) {
    case K_VAR: if (t->u.c.b) { cs[0] = t->u.c.b; return 1; } return 0;
    case K_APP: cs[0] = t->u.c.a; cs[1] = t->u.c.b; return 2;
    case K_LAM: cs[0] = t->u.c.b; if (!domNeeded(t)) return 1; cs[1] = varTy(t->u.c.a); return 2;
    case K_PI: cs[0] = varTy(t->u.c.a); cs[1] = t->u.c.b; return 2;
    default: return 0;
  }
}
/* whether t's typing and its subterms' are all inferred (1), or not (2); by node, for the module */
static TLS IMap trivM; static TLS bool trivInit = false;
void tc_propForget(void);
static TLS int nHint;
void tc_inferForget(void) { nHint = 0; if (trivInit) im_clear(&trivM); if (redexInit) im_clear(&redexM); if (tyAgainInit) im_clear(&tyAgain); tc_propForget(); }
/* EXPOUND_DERIVATION_TYOF: the types of applications that the replay would make by a substitution,
   written out (derivation_tyOfHint): those met since the last inferred typing was made, its premises */
static TLS int *hintV = NULL; static TLS int capHint = 0;
void tc_hintReset(void) { nHint = 0; }
static int hintsOn(void) { static int e = -1; if (e < 0) e = getenv("EXPOUND_DERIVATION_TYOF") ? 1 : 0; return e; }
static void tyHint(Term *t) {
  if (t->kind != K_APP || !hintsOn()) return;
  Term *w = whnf(tyOf(t->u.c.a)), *u = tyOf(t);
  if (w->kind != K_PI || w->u.c.b == u) return;
  if (nHint == capHint) { capHint = capHint ? 2 * capHint : 256; hintV = xrealloc(hintV, capHint * sizeof(int)); }
  hintV[nHint++] = derivation_tyOfHint(t, u);
}
static bool allInferred(Term *t) {
  if (!trivInit) { im_init(&trivM, 4096); trivInit = true; }
  uint64_t v;
  if (im_find(&trivM, t->id, &v)) return v == 1;
  bool r = !ownStep(t, tyOf(t));
  if (r) tyHint(t);
  Term *cs[2]; int n = tyChildren(t, cs);
  for (int k = 0; k < n && r; k++) r = allInferred(cs[k]);
  im_update(&trivM, t->id, r ? 1 : 2);
  return r;
}
static int inferFact(Term *x, bool stated) {
  /* asked for first, so that a shared subterm is gone through once */
  int known;
  if (!stated && derivation_inferKnown(x, &known)) return known;
  size_t m = smark();
  IVec P = {0};
  Term *cs[2]; int n = tyChildren(x, cs);
  for (int k = 0; k < n; k++)
    if (!allInferred(cs[k])) iv_push(&P, ownStep(cs[k], tyOf(cs[k])) ? tyFact(cs[k]) : inferFact(cs[k], false));
  for (int k = 0; k < nHint; k++) iv_push(&P, hintV[k]);
  nHint = 0;
  int i = derivation_infer(x, stated ? tyOf(x) : NULL, P.v, P.n);
  srelease(m);
  return i;
}
static TLS long ownArgTy = 0;
int tc_cycDepth(void);
static Term *infer0(Term *t);
static void tyDerivation(Term *t, Term *u) {
  size_t m = smark();
  /* the structure's type first, then converted */
  Term *stated = u, *su = structTy(t);
  if (su) u = su;
  IVec P = {0};
  const char *rule = NULL;
  switch (t->kind) {
    case K_SORT: rule = "sort"; break;
    case K_CONST: rule = "const"; break;
    case K_LIT: rule = "lit"; break;
    case K_VAR:
      rule = "var";
      if (t->u.c.b) { Term *x = t->u.c.b; iv_push(&P, tyFact(x)); iv_push(&P, stagesOn() ? subFactUp(tyOf(x), varTy(t)) : eqFact(tyOf(x), varTy(t))); }
      break;
    case K_APP: {
      Term *f = t->u.c.a, *a = t->u.c.b;
      Term *tf = tyOf(f), *w = whnf(tf);
      rule = "app";
      iv_push(&P, tyFact(f)); iv_push(&P, derivation_get(tf, w));
      if (w->kind == K_PI) {
        /* the argument's type can be one passed on by a reduction (inheritTy), and its conversion
           to the domain the one under way around this typing (the unfolding being made asks for
           it): no fact to be had here. The argument's own inferred type then, with its typing */
        int ia = tyFact(a), ie = -1; Term *dom = varTy(w->u.c.a), *ta = tyOf(a);
        if (stagesOn()) ie = subFact(ta, dom);
        else if (dom != ta && !derivation_find(dom, ta, &ie) && tc_cycDepth() > 0 && ownBusy < 8 && !(defeq(dom, ta) && derivation_find(dom, ta, &ie))) {
          ownBusy++;
          Term *own = infer0(a); int io = -1, e2 = -1;
          if (own != ta && (own == dom || derivation_find(dom, own, &e2) || (defeq(dom, own) && derivation_find(dom, own, &e2)))) {
            tyDerivation(a, own);
            if (derivation_tyKnown(a, &io) && io != ia) { ownArgTy++; ie = own == dom ? derivation_refl(dom) : e2; derivation_tySet(a, ia); ia = io; }
          }
          ownBusy--;
          if (io < 0 || ie < 0) ie = eqFact(dom, ta);
        } else if (ie < 0) ie = eqFact(dom, ta);
        iv_push(&P, ia); iv_push(&P, ie);
      }
      break;
    }
    case K_LAM: {
      Term *tb = tyOf(t->u.c.b);
      Term *cb = cfg.cheapBeta ? cheapBetaReduce(tb) : tb;
      rule = "lam";
      iv_push(&P, tyFact(t->u.c.b)); iv_push(&P, derivation_get(tb, cb));
      if (strictOn()) { Term *d = varTy(t->u.c.a); iv_push(&P, tyFact(d)); iv_push(&P, whnfFact(tyOf(d))); }
      break;
    }
    case K_PI: {
      Term *d = varTy(t->u.c.a), *b = t->u.c.b;
      rule = "pi";
      iv_push(&P, tyFact(d)); iv_push(&P, whnfFact(tyOf(d))); iv_push(&P, tyFact(b)); iv_push(&P, whnfFact(tyOf(b)));
      break;
    }
    case K_LET: rule = "let"; iv_push(&P, tyFact(t->u.c.b)); break;
    case K_PROJ: {
      Term *e = t->u.pj.e;
      rule = "proj";
      iv_push(&P, tyFact(e)); iv_push(&P, whnfFact(tyOf(e)));
      Spine s = spine(whnf(tyOf(e)));
      iv_cat(&P, constMems(s.h, s.args, s.n));
      IVec st = {0};
      projTypeF(t->u.pj.s, t->x, e, &st);
      iv_cat(&P, st);
      break;
    }
  }
  /* a proof (an application, abstraction, let or projection whose type is a proposition): the
     derivation marks it, and its typing carries the type's typing and sort, which the model's
     reading of a proof as 0 needs */
  if ((t->kind == K_APP || t->kind == K_LAM || t->kind == K_LET || t->kind == K_PROJ) && isProp(u)) {
    iv_push(&P, tyFact(u)); iv_push(&P, whnfFact(tyOf(u)));
    derivation_markProof(t);
  }
  derivation_typing(rule, t, u, P.v, P.n);
  if (stated != u) {
    int p[2];
    if (derivation_tyKnown(t, &p[0])) { p[1] = eqFact(u, stated); derivation_typing("tyconv", t, stated, p, 2); }
  }
  srelease(m);
}
/* With a derivation, the typing fact of an inferred type is made when tyFact asks for it: made
   at every inference, the facts of the types of types and of terms only compared were almost all
   (99.7% in Mathlib.LinearAlgebra.TensorProduct.Tower) never written. A proof is still marked
   here, as tyDerivation marks one. EXPOUND_EAGER_TY: a fact at every inference, as before. */
static Term *infer(Term *t) {
  Term *u = infer0(t);
  if (derivation_on) {
    if (eagerTy()) tyDerivation(t, u);
    else if ((t->kind == K_APP || t->kind == K_LAM || t->kind == K_LET || t->kind == K_PROJ) && isProp(u))
      derivation_markProof(t);
  }
  return u;
}

/* the type of field i of e, a structure s; with the whnf facts of the walk (derivations) */
/* te: e's type, or one equal to it */
static Term *projTypeAt(int s, int i, Term *e, Term *te, IVec *steps) {
  size_t m = smark();
  Term *ety = whnf(te);
  Spine sp = spine(ety);
  if (sp.h->kind != K_CONST) err("projection of a non-structure");
  int I = sp.h->x; LevelList *ls = sp.h->u.ls;
  if (I != s) err("projection: wrong structure");
  CDecl *di = lookup(I);
  if (di && di->kind == C_IND && di->nctors == 1 && !lookup(di->ctors[0])) raise_unknown(di->ctors[0]);
  int ctor, nf;
  CDecl *sd = structLike(I, &ctor, &nf);
  if (!sd) err("projection of a non-structure-like type");
  if (!(i < nf && sp.n == sd->np)) err("projection: bad index or parameters");
  Term **notes = NULL; int nn = 0, cn = 0;
  Term *t = constType(ctor, ls);
  bool prop = i > 0 && isProp(ety);
  int k = 0, ai = 0;
  Term *r;
  for (;;) {
    if (derivation_on) {
      if (nn == cn) { cn = cn ? 2 * cn : 16; Term **x = salloc(cn * sizeof(Term *)); if (nn) memcpy(x, notes, nn * sizeof(Term *)); notes = x; }
      notes[nn++] = t;
    }
    Term *w = whnf(t);
    if (w->kind != K_PI) err("projection: constructor type");
    Term *v = w->u.c.a, *b = w->u.c.b;
    if (ai < sp.n) { t = inst1(b, v, sp.args[ai]); ai++; }
    else if (k == i) { r = varTy(v); break; }
    /* a proof has no projection to data (cProj), so no later field's type can use one, and none is made here */
    else if (prop && !isProp(varTy(v))) { if (fvs_member(varId(v), b->fvs)) err("projection of a proof: its type depends on a data field"); t = b; k++; }
    else { t = inst1(b, v, mkProj(s, k, e)); k++; }
  }
  if (derivation_on) {
    /* the whnf facts of the walk (made in derivation mode even when not asked for, as in SML) */
    int *fs = xmalloc((nn ? nn : 1) * sizeof(int));
    for (int j = 0; j < nn; j++) fs[j] = whnfFact(notes[j]);
    srelease(m);
    if (steps) for (int j = 0; j < nn; j++) iv_push(steps, fs[j]);
    free(fs);
    return r;
  }
  srelease(m);
  return r;
}

/* the type of t inferred (a proof marked), if t has one */
void derivation_typeOf(Term *t) {
  Handler h;
  if (TRY(h)) { tyOf(t); try_pop(&h); }
  else if (g_ex != EX_TYPE) rethrow();   /* a stop at a limit is the proof's, not "no type" */
}
/* t is a proof: its type is a proposition (isProp(t) says that t is one) */
bool isProof(Term *t) {
  Handler h; volatile bool r = false;
  if (TRY(h)) { Term *u = tyOf(t); try_pop(&h); r = isProp(u); }
  else { if (g_ex != EX_TYPE) rethrow(); r = false; }
  return r;
}
/* whether t's type is a proposition, by t's id (ids are never reused): a type's inference and its
   sort's normalisation each time made isProp most of a declaration's check (sampled on
   LinearAlgebra.Contraction: 93% of the time under isProp) */
static TLS IMap propM; static TLS bool propInit = false;
void tc_propForget(void) { if (propInit) im_clear(&propM); }
bool isProp(Term *t) {
  if (!propInit) { im_init(&propM, 4096); propInit = true; }
  uint64_t v;
  if (im_find(&propM, t->id, &v)) return v == 1;
  Handler h; volatile bool r = false;
  if (TRY(h)) { r = lv_isZeroL(sortOf(tyOf(t))); try_pop(&h); }
  else { if (g_ex != EX_TYPE) rethrow(); r = false; }
  im_update(&propM, t->id, r ? 1 : 2);
  return r;
}

/* ---------------- weak head normal forms ---------------- */
static bool whnfCoreFinal(Term *t) {
  switch (t->kind) {
    case K_SORT: case K_PI: case K_LAM: case K_LIT: case K_CONST: return true;
    case K_VAR: return t->u.c.b == NULL;
    default: return false;
  }
}
static Term *whnfStep(Term *t);
Term *whnfCore(Term *t) {
  if (whnfCoreFinal(t)) return t;
  Term *r;
  IMap *cE = cheapProj ? &whnfCoreKE : &whnfCoreE, *cC = cheapProj ? &whnfCoreKC : &whnfCoreC;
  if (tfind(cE, cC, t->id, &r)) { cWhnfCore.h++; return r; }
  cWhnfCore.m++;
  size_t m = smark();
  TVec trail = {0};
  if (derivation_on) tv_push(&trail, t);
  Term *u = t;
  for (;;) {
    if (whnfCoreFinal(u)) { r = u; break; }
    Term *c;
    if (u != t && tfind(cE, cC, u->id, &c)) { inheritTy(u, c); r = c; if (derivation_on) tv_push(&trail, c); break; }
    Term *u2 = whnfStep(u);
    if (!u2) { r = u; break; }
    inheritTy(u, u2);
    if (derivation_on) tv_push(&trail, u2);
    u = u2;
  }
  if (derivation_on) derivation_chain(trail.v, trail.n);
  srelease(m);
  tstore(cE, cC, isEnv(t), t->id, r);
  return r;
}

static Term *whnfCoreK(Term *t) {
  if (!cheapOn()) return whnfCore(t);
  bool o = cheapProj; cheapProj = true; Term *r = whnfCore(t); cheapProj = o; return r;
}
static Term *whnfCoreF(Term *t) { bool o = cheapProj; cheapProj = false; Term *r = whnfCore(t); cheapProj = o; return r; }
static Term *projOfCtor(int i, Term *c) {
  Term *r = NULL;
  size_t m = smark();
  Spine s = spine(c);
  CDecl *d = ctorInfo(s.h);
  if (d && s.n == d->np + d->nf) {
    if (d->np + i >= s.n || i < 0) raise_subscript();
    r = s.args[d->np + i];
  }
  srelease(m);
  return r;
}
static Term *reduceProj(Term *t, int i, Term *e) {
  Term *w = cheapProj ? whnfCore(e) : whnf(e);
  Term *r = projOfCtor(i, w);
  if (r && derivation_on) {
    size_t m = smark();
    IVec P = {0};
    iv_push(&P, derivation_get(e, w));
    if (projNzOn()) {
      /* the arguments' memberships follow in the model from c ps fs \<noteq> 0, as e is in its
         structure type: e's type and its whnf S ps */
      iv_push(&P, tyFact(e)); iv_push(&P, whnfFact(tyOf(e)));
      derivation_eq("projT", t, r, P.v, P.n, NULL, 0, NULL, 0);
    } else {
      Spine s = spine(w);
      iv_cat(&P, constMems(s.h, s.args, s.n));
      derivation_eq("proj", t, r, P.v, P.n, NULL, 0, NULL, 0);
    }
    srelease(m);
  }
  return r;
}
/* stages: the constructor's application with the levels of the recursor's type (ls from off on) for
   its own, if those differ: the model's equations of a recursor are at one list of levels. By the
   constructor's theorem at two levels, so for the derivation only. pars: the recursor's np parameters. They take
   the place of the constructor's own where one of those has a type too large for the levels ls (List.{1} F, for
   F small, under Quot.mk at the level of List.{0} F) */
static Term *ctorAt(Term *m, LevelList *ls, int off, Term **pars, int np) {
  if (!stagesOn() || !(derivation_on || stage_need())) return m;
  size_t mk_ = smark();
  Spine s = spine(m);
  Term *r = m;
  if (s.h->kind == K_CONST && s.h->u.ls->n > 0 && off >= 0 && s.h->u.ls->n + off <= ls->n) {
    int k = s.h->u.ls->n;
    bool same = true;
    for (int i = 0; i < k; i++) if (!lv_eq(s.h->u.ls->l[i], ls->l[off + i])) same = false;
    if (!same) {
      Term *c2 = mkConst(s.h->x, ll_intern(ls->l + off, k)); bool fits = true;
      Term *T = whnf(tyOf(c2));
      for (int j = 0; fits && j < np && j < s.n && T->kind == K_PI; j++) { fits = subtypeT(tyOf(s.args[j]), varTy(T->u.c.a)); T = whnf(inst1(T->u.c.b, T->u.c.a, s.args[j])); }
      if (!fits && s.n >= np) for (int j = 0; j < np; j++) s.args[j] = pars[j];
      Term *m2 = mkApps(c2, s.args, s.n);
      if (defeq(m, m2)) r = m2;
    }
  }
  srelease(mk_);
  return r;
}
/* the class of a type among those of a larger level (Sort of the same, by Cardinal.isEquivalent): by the theorem
   Cardinal.mk._stage, which speaks of Cardinal.mk, so through that. tr: the steps after m; m itself if it is not one */
static Term *cardAt(Term *m, Term *A, TVec *tr) {
  static int nMk = -1; if (nMk < 0) nMk = name_intern("Cardinal.mk");
  CDecl *d = lookup(nMk);
  if (!stagesOn() || !(derivation_on || stage_need()) || !d || d->nlps != 1) return m;
  size_t mk_ = smark();
  Spine s = spine(m); Term *r = m, *A1 = whnf(s.args[0]), *A2 = whnf(A), *c1 = NULL, *c2 = NULL;
  if (A1->kind == K_SORT && A2->kind == K_SORT && !lv_eq(A1->u.l, A2->u.l)) {
    Level *l1 = A1->u.l->kind == L_SUCC ? A1->u.l->a : NULL, *l2 = A2->u.l->kind == L_SUCC ? A2->u.l->a : NULL;
    if (l1 && l2) {
      c1 = mkApp(mkConst(nMk, ll_intern(&l1, 1)), s.args[2]); c2 = mkApp(mkConst(nMk, ll_intern(&l2, 1)), s.args[2]);
      if (defeq(m, c1) && defeq(c1, c2)) r = whnf(c2);
    }
  }
  srelease(mk_);
  /* tr is in the scratch space: only now */
  if (r != m) { tv_push(tr, c1); tv_push(tr, c2); tv_push(tr, r); }
  return r;
}
static Term *quotRed(Term *f, Term **args, int n, int qi, int fi) {
  if (n <= qi) return NULL;
  Term *m1 = whnf(args[qi]), *m0 = m1; TVec ca = {0};
  size_t mk_ = smark();
  Spine s = spine(m0);
  if (qi >= 2 && s.h->kind == K_CONST && s.h->x == nQuotMk && s.n == 3) {
    if ((derivation_on || stage_need()) && !defeq(args[0], s.args[0])) { m0 = cardAt(m1, args[0], &ca); if (m0 != m1) s = spine(m0); }
    if (m0 == m1) { m0 = ctorAt(m1, f->u.ls, 0, args, 2); s = spine(m0); }
  }
  Term *r = NULL;
  /* for the derivation, Quot.mk's type and relation are the eliminator's up to conversion: the
     model's quotient takes its relation through a choice, so the equations are part of the fact */
  if (s.h->kind == K_CONST && s.h->x == nQuotMk && s.n == 3 &&
      (!derivation_on || qi < 2 || (defeq(args[0], s.args[0]) && defeq(args[1], s.args[1])))) {
    r = mkApps(mkApp(args[fi], s.args[2]), args + qi + 1, n - qi - 1);
    if (derivation_on) {
      /* the major's chain, the memberships of the arguments up to the function's, then of
         Quot.mk's, then the equations of its type and relation to the eliminator's: the model's
         lemma (quotlift_iota) takes them */
      IVec P = {0};
      TVec ch = {0}; tv_push(&ch, args[qi]); tv_push(&ch, m1);
      if (ca.n) for (int j = 0; j < ca.n; j++) tv_push(&ch, ca.v[j]); else tv_push(&ch, m0);
      iv_push(&P, derivation_chain(ch.v, ch.n));
      iv_cat(&P, constMems(f, args, qi));
      iv_cat(&P, constMems(s.h, s.args, s.n));
      if (qi >= 2) { iv_push(&P, derivation_get(args[0], s.args[0])); iv_push(&P, derivation_get(args[1], s.args[1])); }
      derivation_eq("quot", mkApps(f, args, n), r, P.v, P.n, NULL, 0, NULL, 0);
    }
  }
  srelease(mk_);
  return r;
}
static Term *natLitToCtor(Term *lit) {
  if (mpz_sgn(lit->u.n) == 0) return mkConst(nZero, ll_empty);
  mpz_t k; mpz_init(k); mpz_sub_ui(k, lit->u.n, 1);
  Term *l = mkLit(k); mpz_clear(k);
  return mkApp(mkConst(nSucc, ll_empty), l);
}
static Term *toCtorWhenK(CDecl *rec, Term *major) {
  if (rec->recInd < 0 || rec->nrules != 1) return major;
  int I = rec->recInd, ctor = rec->rules[0].ctor;
  Term *ty = whnf(tyOf(major));
  size_t m = smark();
  Spine s = spine(ty);
  CDecl *di = lookup(I);
  Term *res = major;
  if (s.h->kind == K_CONST && di && di->kind == C_IND) {
    if (!(s.h->x != I || s.n < di->np)) {
      Term *mm = mkApps(mkConst(ctor, s.h->u.ls), s.args, di->np);
      if (defeq(ty, tyOf(mm))) {
        if (derivation_on) {
          IVec P = {0};
          int l[2]; l[0] = derivation_get(tyOf(major), ty); l[1] = derivation_get(ty, tyOf(mm));
          iv_push(&P, derivation_trans(l, 2)); iv_push(&P, tyFact(major)); iv_push(&P, tyFact(mm));
          iv_push(&P, tyFact(tyOf(major))); iv_push(&P, whnfFact(tyOf(tyOf(major))));
          derivation_eq("pirr", major, mm, P.v, P.n, NULL, 0, NULL, 0);
        }
        res = mm;
      }
    }
  }
  srelease(m);
  return res;
}
static Term *toCtorWhenStruct(int I, Term *major) {
  int ctor, nf;
  CDecl *d = structLike(I, &ctor, &nf);
  if (!d) return major;
  Term *ty = whnf(tyOf(major));
  size_t m = smark();
  Spine s = spine(ty);
  Term *res = major;
  if (s.h->kind == K_CONST) {
    if (!(s.h->x != I || s.n != d->np || isProp(ty))) {
      Term **as = salloc((s.n + nf + 1) * sizeof(Term *));
      for (int j = 0; j < s.n; j++) as[j] = s.args[j];
      for (int j = 0; j < nf; j++) as[s.n + j] = mkProj(I, j, major);
      Term *mm = mkApps(mkConst(ctor, s.h->u.ls), as, s.n + nf);
      if (derivation_on) { int p[2]; p[0] = tyFact(major); p[1] = whnfFact(tyOf(major)); derivation_eq("etaCtor", major, mm, p, 2, NULL, 0, NULL, 0); }
      inheritTy(major, mm);
      res = mm;
    }
  }
  srelease(m);
  return res;
}
static Term *iota(CDecl *rec, Term *f, LevelList *ls, Term **args, int n) {
  int majorIdx = rec->np + rec->nmot + rec->nmin + rec->ni;
  if (n <= majorIdx) return NULL;
  Term *major0 = args[majorIdx];
  Term *major1 = rec->k ? toCtorWhenK(rec, major0) : major0;
  Term *major2 = whnf(major1);
  Term *major3 = major2->kind == K_LIT ? natLitToCtor(major2) : major2;
  if (derivation_on) derivation_eq("natLit", major2, major3, NULL, 0, NULL, 0, NULL, 0);
  Term *major = rec->recInd >= 0 ? (isCtorApp(major3) ? major3 : toCtorWhenStruct(rec->recInd, major3)) : major3;
  Term *major4 = major;
  if (rec->recInd >= 0 && !rec->k && isCtorApp(major)) {
    CDecl *di = lookup(rec->recInd);
    if (di) major = ctorAt(major, ls, rec->nlps - di->nlps, args, rec->np);
  }
  size_t m = smark();
  Spine ms = spine(major);
  Term *r = NULL;
  if (ms.h->kind == K_CONST) {
    Rule *rule = NULL;
    for (int j = 0; j < rec->nrules; j++) if (rec->rules[j].ctor == ms.h->x) { rule = &rec->rules[j]; break; }
    if (rule && ms.n >= rule->nf) {
      uint64_t key = pair_key(rule->rhs->id, f->id);
      Term *rhs2;
      if (!tfind(&unfoldE, &unfoldC, key, &rhs2)) {
        LSubst *s = levelSubst(rec->lps, rec->nlps, ls);
        rhs2 = instLevels(s, rec->nlps, rule->rhs);
        tstore(&unfoldE, &unfoldC, isEnv(f), key, rhs2);
      }
      int npre = rec->np + rec->nmot + rec->nmin;
      Term **pa = salloc((npre + rule->nf + 1) * sizeof(Term *));
      for (int j = 0; j < npre; j++) pa[j] = args[j];
      for (int j = 0; j < rule->nf; j++) pa[npre + j] = ms.args[ms.n - rule->nf + j];
      r = mkApps(beta(rhs2, pa, npre + rule->nf), args + majorIdx + 1, n - majorIdx - 1);
      if (derivation_on) {
        Term *t = mkApps(f, args, n);
        IVec P = {0};
        Term *ch[6] = {major0, major1, major2, major3, major4, major};
        iv_push(&P, derivation_chain(ch, 6));
        iv_push(&P, tyFact(t));
        iv_cat(&P, constMems(f, args, majorIdx + 1));   /* the major's too: Eq.rec's value takes it */
        iv_cat(&P, constMems(ms.h, ms.args, ms.n));
        int nums[2] = {rule->nf, majorIdx};
        derivation_eq("iota", t, r, P.v, P.n, NULL, 0, nums, 2);
      }
    }
  }
  srelease(m);
  return r;
}
/* ---------------- equations of implemented recursors ----------------
   A theorem ImplAux.Iota.<c> (lean/ImplGen.lean) states  ∀ xs, R as (c bs) = rhs  for a recursor
   R that is a definition (an implementation): Lean's own declarations rely on R computing at a
   constructor, which its implementation does only up to proof. As the deep chain (lean_module.ML,
   s_rule), the checked theorem becomes a rule of whnf: R as' t' with t' reducing to c bs' is
   rewritten to rhs, the theorem instantiated, instead of unfolding R. Each xs is one of the as
   or a field among the bs; the instantiated left side must be the term itself (derivation:
   "eqn", from the theorem's membership). */
typedef struct EqRule {
  int thm, ctor;      /* the theorem, the constructor */
  int na, nb, nx;     /* the arguments of R before the major, the major's arguments, the binders */
  int *src;           /* per binder: i (as) or -(j+1) (bs) */
  struct EqRule *next;
} EqRule;
static IMap eqRules;              /* R -> EqRule list */
static bool eqRulesInit = false;
TLS long eqRuleSteps = 0, eqRuleMisses = 0;

void tc_addEqRule(int thm) {
  if (!eqRulesInit) { im_init(&eqRules, 256); im_share(&eqRules); im_init(&implCtors, 256); im_share(&implCtors); implCtorsInit = true; eqRulesInit = true; }
  CDecl *d = lookup(thm);
  if (!d) return;
  size_t m = smark();
  Term *t = d->ty;
  Term *vs[256]; int nx = 0;
  while (t->kind == K_PI && nx < 256) { vs[nx++] = t->u.c.a; t = t->u.c.b; }
  const char *why = NULL;
  Spine e = spine(t);
  if (e.h->kind != K_CONST || strcmp(name_str(e.h->x), "Eq") != 0 || e.n != 3) why = "not an equation";
  Spine l = {0}, c = {0};
  if (!why) { l = spine(e.args[1]); if (l.h->kind != K_CONST || l.n < 1) why = "the left side is not a constant applied"; }
  if (!why) {
    LevelList *ls = l.h->u.ls;
    if (ls->n != d->nlps) why = "levels";
    for (int k = 0; !why && k < ls->n; k++) if (ls->l[k]->kind != L_PARAM || ls->l[k]->p != d->lps[k]) why = "levels";
  }
  if (!why) { c = spine(l.args[l.n - 1]); if (c.h->kind != K_CONST) why = "the major is not a constructor applied"; }
  int *src = palloc((nx ? nx : 1) * sizeof(int));
  for (int k = 0; !why && k < nx; k++) {
    src[k] = INT32_MIN;
    for (int i = 0; i < l.n - 1 && src[k] == INT32_MIN; i++) if (l.args[i] == vs[k]) src[k] = i;
    for (int j = 0; j < c.n && src[k] == INT32_MIN; j++) if (c.args[j] == vs[k]) src[k] = -(j + 1);
    if (src[k] == INT32_MIN) why = "a binder that is not an argument";
  }
  if (why) { printf("    %s: no rule (%s)\n", name_str(thm), why); srelease(m); return; }
  EqRule *r = palloc(sizeof(EqRule));
  r->thm = thm; r->ctor = c.h->x; r->na = l.n - 1; r->nb = c.n; r->nx = nx; r->src = src;
  uint64_t v; r->next = im_find(&eqRules, (uint64_t)l.h->x, &v) ? (EqRule *)(uintptr_t)v : NULL;
  im_update(&eqRules, (uint64_t)l.h->x, (uint64_t)(uintptr_t)r);
  { const char *a = name_str(thm) + 13, *b = name_str(c.h->x); size_t la = strlen(a), lb = strlen(b);
    if (la >= lb && strcmp(a + la - lb, b) == 0) { im_update(&implCtors, (uint64_t)c.h->x, 1); im_update(&implCtors, (uint64_t)l.h->x, 1); } }
  if (cfg.verbose) printf("    rule of %s at %s: %s\n", name_str(l.h->x), name_str(c.h->x), name_str(thm));
  srelease(m);
}

static EqRule *rulesOf(int R) {
  uint64_t v;
  return eqRulesInit && im_find(&eqRules, (uint64_t)R, &v) ? (EqRule *)(uintptr_t)v : NULL;
}
static EqRule *ruleAt(EqRule *rs, Term *t) {
  Term *h = headOf(t);
  if (h->kind != K_CONST) return NULL;
  for (EqRule *r = rs; r; r = r->next) if (r->ctor == h->x) return r;
  return NULL;
}
/* t reduced until a constructor of the rules shows (whnfCore, then unfolding), or NULL; *fact:
   t == that, in the derivation */
static Term *reduceNat(Term *t);
static Term *toRuleCtor(Term *t, EqRule *rs, int *fact) {
  size_t m = smark();
  TVec trail = {0};
  if (derivation_on) tv_push(&trail, t);
  Term *u = t, *r = NULL;
  for (;;) {
    Term *c = whnfCoreF(u);
    inheritTy(u, c);
    if (derivation_on) tv_push(&trail, c);
    if (ruleAt(rs, c)) { r = c; break; }
    /* as whnf: operations on literals computed first, never unfolded (Nat.beq of large numbers) */
    Term *x = reduceNat(c);
    if (traceOn > 0) { traceL = t; traceR = NULL; traceWhy = "toRuleCtor"; }
    if (x) inheritTy(c, x); else x = unfold(c);
    if (!x) break;
    if (derivation_on) tv_push(&trail, x);
    u = x;
  }
  if (r && derivation_on) *fact = derivation_chain(trail.v, trail.n);
  srelease(m);
  return r;
}
static bool appEq(Term *t, Term *s);
/* f args converts to the instantiated left side l, argument by argument */
static bool eqnConv(Term *f, Term **args, int n, int na, Term *l) {
  Spine x = spine(l);
  if (x.h != f || x.n != na + 1) return false;
  return appEq(mkApps(f, args, n), mkApps(l, args + na + 1, n - na - 1));
}
static Term *eqnRed(Term *f, Term **args, int n) {
  EqRule *rs = rulesOf(f->x);
  if (!rs || n <= rs->na) return NULL;
  int na = rs->na, chain = 0;
  Term *major0 = args[na];
  Term *major = toRuleCtor(major0, rs, &chain);
  if (!major) return NULL;
  EqRule *rule = ruleAt(rs, major);
  size_t m = smark();
  Spine ms = spine(major);
  Term *res = NULL;
  if (!(rule->na == na && ms.n == rule->nb) && cfg.verbose && eqRuleMisses < 20) {
    eqRuleMisses++;
    printf("    rule %s: not applied: %d arguments before the major (rule: %d), %d of the constructor (rule: %d)\n",
           name_str(rule->thm), na, rule->na, ms.n, rule->nb);
  }
  if (rule->na == na && ms.n == rule->nb) {
    Term **vals = salloc((rule->nx ? rule->nx : 1) * sizeof(Term *));
    for (int k = 0; k < rule->nx; k++) vals[k] = rule->src[k] >= 0 ? args[rule->src[k]] : ms.args[-rule->src[k] - 1];
    Term *thmC = mkConst(rule->thm, f->u.ls);
    Term *T = tyOf(thmC);
    for (int k = 0; k < rule->nx && T; k++) T = T->kind == K_PI ? inst1(T->u.c.b, T->u.c.a, vals[k]) : NULL;
    Spine e = T ? spine(T) : (Spine){0};
    Term **la = salloc((na + 1) * sizeof(Term *));
    for (int j = 0; j < na; j++) la[j] = args[j];
    la[na] = major;
    Term *lhs = mkApps(f, la, na + 1);
    if (T && e.n == 3 && e.args[1] == lhs) {
      res = mkApps(e.args[2], args + na + 1, n - na - 1);
      eqRuleSteps++;
      if (derivation_on) {
        Term *t = mkApps(f, args, n);
        IVec P = {0};
        iv_push(&P, chain);
        iv_push(&P, tyFact(thmC));
        iv_cat(&P, constMems(thmC, vals, rule->nx));
        int nums[2] = {na, rule->nx};
        derivation_eq("eqn", t, res, P.v, P.n, &thmC, 1, nums, 2);
      }
    } else if (T && e.n == 3 && eqnConv(f, args, n, na, e.args[1])) {
      /* the left side up to conversion: an index of the recursor that is the major's only so (the
         nil of a path from x to y, y reducing to x). As Lean, whose rule looks at neither: the
         arguments converted (congApp), then the rule. Not applied, R was unfolded, and an
         encoded inductive type's R into an encoding where the indices are equal by a proof only */
      Term *t = mkApps(f, args, n), *t1 = mkApps(e.args[1], args + na + 1, n - na - 1);
      res = mkApps(e.args[2], args + na + 1, n - na - 1);
      eqRuleSteps++;
      if (derivation_on) {
        Spine l1 = spine(e.args[1]);
        IVec P = {0};
        iv_push(&P, derivation_refl(l1.args[na]));
        iv_push(&P, tyFact(thmC));
        iv_cat(&P, constMems(thmC, vals, rule->nx));
        int nums[2] = {na, rule->nx}, q[2];
        q[0] = derivation_get(t, t1);
        q[1] = derivation_eq("eqn", t1, res, P.v, P.n, &thmC, 1, nums, 2);
        derivation_trans(q, 2);
      }
    } else {
      eqRuleMisses++;
      if (cfg.verbose && eqRuleMisses <= 20) {
        char *a = term_str(60, lhs), *b = T && e.n == 3 ? term_str(60, e.args[1]) : xstrdup("?");
        printf("    rule %s: the left side differs: %s vs %s\n", name_str(rule->thm), a, b);
        free(a); free(b);
      }
    }
  }
  srelease(m);
  return res;
}

static Term *reduceRec(Term *f, Term **args, int n) {
  if (f->kind != K_CONST) return NULL;
  CDecl *d = lookup(f->x);
  if (!d) return NULL;
  traceStep(&traceIota, f->x);
  if (d->kind == C_REC) return iota(d, f, f->u.ls, args, n);
  if (d->kind == C_DEF) return eqnRed(f, args, n);
  if (d->kind == C_QUOT && d->quot == 2) return quotRed(f, args, n, 5, 3);
  if (d->kind == C_QUOT && d->quot == 3) return quotRed(f, args, n, 4, 3);
  return NULL;
}

/* one step of whnf_core, or NULL */
static Term *whnfStep(Term *t) {
  tick();
  switch (t->kind) {
    case K_VAR:
      if (t->u.c.b) { if (derivation_on) derivation_eq("zeta", t, t->u.c.b, NULL, 0, NULL, 0, NULL, 0); return t->u.c.b; }
      return NULL;
    case K_LET: {
      Term *r = inst1(t->u.c.b, t->u.c.a, varVal(t->u.c.a));
      if (derivation_on) derivation_eq("zeta", t, r, NULL, 0, NULL, 0, NULL, 0);
      return r;
    }
    case K_PROJ: return reduceProj(t, t->x, t->u.pj.e);
    case K_APP: {
      size_t m = smark();
      Spine s = spine(t);
      Term *f0 = s.h, *f = whnfCore(f0), *r;
      if (f->kind == K_LAM) {
        r = beta(f, s.args, s.n);
        if (derivation_on) {
          Term *t2 = mkApps(f, s.args, s.n);
          int p = derivation_get(f0, f), nums = s.n;
          derivation_eq("congFun", t, t2, &p, 1, NULL, 0, &nums, 1);
          IVec bm = betaMems(f, s.args, s.n);
          derivation_eq("beta", t2, r, bm.v, bm.n, NULL, 0, NULL, 0);
          Term *ch[3] = {t, t2, r};
          derivation_chain(ch, 3);
        }
      } else if (f == f0) r = reduceRec(f, s.args, s.n);
      else {
        r = mkApps(f, s.args, s.n);
        if (derivation_on) { int p = derivation_get(f0, f), nums = s.n; derivation_eq("congFun", t, r, &p, 1, NULL, 0, &nums, 1); }
      }
      srelease(m);
      return r;
    }
    default: return NULL;
  }
}

/* the value of a Nat literal or Nat.zero after whnf */
static bool natValue(Term *t, mpz_t out) {
  Term *w = whnf(t);
  if (w->kind == K_LIT) { mpz_set(out, w->u.n); return true; }
  if (w->kind == K_CONST && w->u.ls->n == 0 && w->x == nZero) { mpz_set_ui(out, 0); return true; }
  return false;
}
static long log2z(const mpz_t x) { return mpz_sgn(x) <= 0 ? 0 : (long)mpz_sizeinbase(x, 2) - 1; }
/* in derivation mode, an operation is computed on literals only once the theorems of
   ImplAux.NatOp that determine it (and the operations it is made of) are checked: the
   derivation's fact is proved from them (Sem_Cert natop_*); the others go by definitions */
static const char **natOpThms(int c) {
  static const char *add[] = {"add_zero", "add_succ", NULL};
  static const char *mul[] = {"add_zero", "add_succ", "mul_zero", "mul_succ", NULL};
  static const char *sub[] = {"pred_zero", "pred_succ", "sub_zero", "sub_succ", NULL};
  static const char *pow[] = {"add_zero", "add_succ", "mul_zero", "mul_succ", "pow_zero", "pow_succ", NULL};
  static const char *ble[] = {"ble_zz", "ble_zs", "ble_sz", "ble_ss", NULL};
  static const char *beq[] = {"beq_zz", "beq_zs", "beq_sz", "beq_ss", NULL};
  /* div and mod by natop_divmod: with add, mul and ble */
  static const char *divmod[] = {"div_zero", "div_mod", "mod_lt", "add_zero", "add_succ", "mul_zero", "mul_succ",
                                 "ble_zz", "ble_zs", "ble_sz", "ble_ss", NULL};
  /* the bitwise operations by their halves (natop_land and the like): with add, mul, div, mod and beq,
     lor and xor with sub too; the shifts with mul, or div; gcd by Euclid's step, with mod */
  static const char *land[] = {"land_zl", "land_sz", "land_ss", "add_zero", "add_succ", "mul_zero", "mul_succ",
                               "div_zero", "div_mod", "mod_lt", "ble_zz", "ble_zs", "ble_sz", "ble_ss",
                               "beq_zz", "beq_zs", "beq_sz", "beq_ss", NULL};
  static const char *lor[] = {"lor_zl", "lor_sz", "lor_ss", "add_zero", "add_succ", "mul_zero", "mul_succ",
                              "pred_zero", "pred_succ", "sub_zero", "sub_succ",
                              "div_zero", "div_mod", "mod_lt", "ble_zz", "ble_zs", "ble_sz", "ble_ss",
                              "beq_zz", "beq_zs", "beq_sz", "beq_ss", NULL};
  static const char *xor[] = {"xor_zl", "xor_sz", "xor_ss", "add_zero", "add_succ", "mul_zero", "mul_succ",
                              "pred_zero", "pred_succ", "sub_zero", "sub_succ",
                              "div_zero", "div_mod", "mod_lt", "ble_zz", "ble_zs", "ble_sz", "ble_ss",
                              "beq_zz", "beq_zs", "beq_sz", "beq_ss", NULL};
  static const char *shl[] = {"shl_zero", "shl_succ", "add_zero", "add_succ", "mul_zero", "mul_succ", NULL};
  static const char *shr[] = {"shr_zero", "shr_succ", "div_zero", "div_mod", "mod_lt", "add_zero", "add_succ",
                              "mul_zero", "mul_succ", "ble_zz", "ble_zs", "ble_sz", "ble_ss", NULL};
  static const char *gcd[] = {"gcd_zero", "gcd_succ", "div_zero", "div_mod", "mod_lt", "add_zero", "add_succ",
                              "mul_zero", "mul_succ", "ble_zz", "ble_zs", "ble_sz", "ble_ss", NULL};
  static const char *none[] = {NULL};
  const char **ts = c == nSucc ? none : c == nAdd ? add : c == nMul ? mul : c == nSub ? sub :
                    c == nPow ? pow : c == nOpBle ? ble : c == nOpBeq ? beq : c == nDiv || c == nMod ? divmod :
                    c == nLand ? land : c == nLor ? lor : c == nXor ? xor : c == nShl ? shl : c == nShr ? shr :
                    c == nGcd ? gcd : NULL;
  return ts;
}
/* the theorems that a constant's operation on literals rests on, for the choice of what is checked (EXPOUND_THEOREMS) */
void tc_natOpNeeds(int c, void (*f)(int)) {
  const char **ts = natOpThms(c); if (c == nBle || c == nBeq) f(c == nBle ? nBleEq : nBeqEq);
  for (; ts && *ts; ts++) { char b[128]; snprintf(b, sizeof b, "ImplAux.NatOp.%s", *ts); f(name_intern(b)); }
}
/* the place of the theorem whose proof is checked (its statement, and with threads the module's later ones, are there before the proof
   (decl1 and proofCheck in loader.c), else 0: its proof uses no rule that rests on itself or on a later theorem */
TLS long tc_proofSeq = 0;
static bool thmReady(int c) { CDecl *d = lookup(c); return d && (tc_proofSeq == 0 || d->seq < tc_proofSeq); }
static bool natOpReady(int c) {
  const char **ts = natOpThms(c);
  if (!ts) return false;
  for (; *ts; ts++) {
    char b[128]; snprintf(b, sizeof b, "ImplAux.NatOp.%s", *ts);
    if (!thmReady(name_intern(b))) return false;
  }
  return true;
}
/* the arguments of t closed once their projections of constructors and the like are reduced
   (whnfCore): an argument Prod.1 (Prod.mk a b), with locals in b but not in a, is computed on.
   The whole term, as Lean's kernel tests it, would refuse it: then Nat.beq of large literals
   goes by its definition (the structure recursors of the implementations leave such
   projections where the kernel's iota put the field) */
static bool natArgsClosed(Term *t) {
  if (!freeLocals(t)) return true;
  size_t m = smark();
  Spine s = spine(t);
  bool r = s.n > 0;
  for (int j = 0; r && j < s.n; j++) r = !freeLocals(whnfCore(s.args[j]));
  srelease(m);
  return r;
}
static Term *reduceNat0(Term *t) {
  if (!natArgsClosed(t)) return NULL;
  if (derivation_on) {
    Term *h0 = t; while (h0->kind == K_APP) h0 = h0->u.c.a;
    if (h0->kind == K_CONST && !natOpReady(h0->x)) return NULL;
  }
  size_t m = smark();
  Spine s = spine(t);
  Term *r = NULL;
  Term *h = s.h;
  if (h->kind == K_CONST && h->u.ls->n == 0) {
    int c = h->x;
    mpz_t x, y, z; mpz_inits(x, y, z, NULL);
    if (s.n == 1) {
      if (c == nSucc) { if (natValue(s.args[0], x)) { mpz_add_ui(z, x, 1); r = mkLit(z); } }
    } else if (s.n == 2) {
      bool bin = c == nAdd || c == nSub || c == nMul || c == nDiv || c == nMod || c == nGcd || c == nPow ||
                 c == nLand || c == nLor || c == nXor || c == nShl || c == nShr || c == nOpBle || c == nOpBeq;
      bool pred = c == nBeq || c == nBle;
      if (bin) {
        if (natValue(s.args[0], x) && natValue(s.args[1], y)) {
          if (log2z(x) > 1048576 || log2z(y) > 1048576)
            printf("    [big nat] %s of %ld and %ld bits\n", name_str(c), log2z(x), log2z(y));
          bool some = true;
          if (c == nAdd) mpz_add(z, x, y);
          else if (c == nSub) { if (mpz_cmp(x, y) > 0) mpz_sub(z, x, y); else mpz_set_ui(z, 0); }
          else if (c == nMul) mpz_mul(z, x, y);
          else if (c == nDiv) { if (mpz_sgn(y) == 0) mpz_set_ui(z, 0); else mpz_fdiv_q(z, x, y); }
          else if (c == nMod) { if (mpz_sgn(y) == 0) mpz_set(z, x); else mpz_fdiv_r(z, x, y); }
          else if (c == nGcd) mpz_gcd(z, x, y);
          else if (c == nPow) {
            if (mpz_cmp_ui(y, 16777216) > 0) some = false;
            else {
              unsigned long b = mpz_get_ui(y);
              if (mpz_cmp_ui(x, 1) > 0 && (double)(log2z(x) + 1) * (double)b > 268435456.0) {
                printf("    [big nat] Nat.pow of a %ld-bit number to the %lu\n", log2z(x) + 1, b);
                cfg.bigNatStops++;
                mpz_clears(x, y, z, NULL);
                raise_timeout();
              }
              mpz_pow_ui(z, x, b);
            }
          }
          else if (c == nOpBle) mpz_set_ui(z, mpz_cmp(x, y) <= 0 ? 1 : 0);
          else if (c == nOpBeq) mpz_set_ui(z, mpz_cmp(x, y) == 0 ? 1 : 0);
          else if (c == nLand) mpz_and(z, x, y);
          else if (c == nLor) mpz_ior(z, x, y);
          else if (c == nXor) mpz_xor(z, x, y);
          else if (c == nShl) { if (mpz_cmp_ui(y, 16777216) > 0) some = false; else mpz_mul_2exp(z, x, mpz_get_ui(y)); }
          else { if (mpz_cmp_ui(y, 16777216) > 0) mpz_set_ui(z, 0); else mpz_fdiv_q_2exp(z, x, mpz_get_ui(y)); }
          if (some) {
            if (mpz_sgn(z) > 0 && log2z(z) > 67108864) {
              printf("    [big nat] %s: a result of %ld bits\n", name_str(c), log2z(z));
              cfg.bigNatStops++;
              mpz_clears(x, y, z, NULL);
              raise_timeout();
            }
            r = mkLit(z);
          }
        }
      } else if (pred) {
        if (natValue(s.args[0], x) && natValue(s.args[1], y)) {
          bool b = c == nBeq ? mpz_cmp(x, y) == 0 : mpz_cmp(x, y) <= 0;
          r = mkConst(b ? nTrue : nFalse, ll_empty);
        }
      }
    }
    mpz_clears(x, y, z, NULL);
  }
  srelease(m);
  return r;
}
/* in derivation mode: small arithmetic of structural definitions goes by the definitions */
static bool derivationUnfoldsNat(Term *t) {
  size_t m = smark();
  Spine s = spine(t);
  bool r = false;
  if (s.h->kind == K_CONST && s.h->u.ls->n == 0) {
    int c = s.h->x;
    /* closed first: natValue's whnf of an open argument (x + 32768) computes it by definitions */
    if ((c == nAdd || c == nSub || c == nMul || c == nPow || c == nBeq || c == nBle) && s.n == 2 && natArgsClosed(t)) {
      mpz_t x; mpz_init(x);
      bool small = true;
      for (int j = 0; j < 2 && small; j++) small = natValue(s.args[j], x) && mpz_cmp_si(x, cfg.derivationNatUnfold) <= 0;
      mpz_clear(x);
      if (small) {
        Term *q = reduceNat0(t);
        if (q) r = q->kind == K_LIT ? mpz_cmp_si(q->u.n, cfg.derivationNatUnfold) <= 0 : true;
      }
    }
  }
  srelease(m);
  return r;
}
/* in derivation mode: Nat.ble a b = toBool (ImplAux.NatOp.ble a b) on literals, by the theorem
   ImplAux.NatOp.ble_eq once it is checked (Nat.beq alike); the operation then on the literals */
static Term *boolOpByEq(Term *t) {
  if (!natArgsClosed(t)) return NULL;
  size_t m = smark();
  Spine s = spine(t);
  Term *r = NULL;
  if (s.h->kind == K_CONST && s.h->u.ls->n == 0 && s.n == 2 && (s.h->x == nBle || s.h->x == nBeq)) {
    int thm = s.h->x == nBle ? nBleEq : nBeqEq;
    mpz_t x; mpz_init(x);
    bool lits = natValue(s.args[0], x) && natValue(s.args[1], x);
    mpz_clear(x);
    if (lits && thmReady(thm) && natOpReady(s.h->x == nBle ? nOpBle : nOpBeq)) {
      Term *thmC = mkConst(thm, ll_empty);
      Term *T = tyOf(thmC);
      for (int k = 0; k < 2 && T; k++) T = T->kind == K_PI ? inst1(T->u.c.b, T->u.c.a, s.args[k]) : NULL;
      Spine e = T ? spine(T) : (Spine){0};
      if (T && e.n == 3 && e.args[1] == t) {
        r = e.args[2];
        IVec P = {0};
        iv_push(&P, tyFact(thmC));
        iv_cat(&P, constMems(thmC, s.args, 2));
        int nums[1] = {2};
        derivation_eq("thmEq", t, r, P.v, P.n, &thmC, 1, nums, 1);
      }
    }
  }
  srelease(m);
  return r;
}
static Term *reduceNat(Term *t) {
  if (derivation_on && cfg.derivationNatUnfold > 0 && derivationUnfoldsNat(t)) return NULL;
  if (derivation_on) { Term *q = boolOpByEq(t); if (q) return q; }
  Term *r = reduceNat0(t);
  if (r && derivation_on) {
    size_t m = smark();
    Spine s = spine(t);
    int *p = salloc((s.n ? s.n : 1) * sizeof(int));
    for (int j = 0; j < s.n; j++) p[j] = whnfFact(s.args[j]);
    derivation_eq("nat", t, r, p, s.n, NULL, 0, NULL, 0);
    srelease(m);
  }
  return r;
}

/* EXPOUND_WHNF_MID=0 turns off the lookup of whnf's cache on its intermediate terms */
static int whnfMid(void) { static int e = -1; if (e < 0) { const char *s = getenv("EXPOUND_WHNF_MID"); e = s ? atoi(s) != 0 : 1; } return e; }
Term *whnf(Term *t) {
  switch (t->kind) {
    case K_SORT: case K_PI: case K_LAM: case K_LIT: return t;
    case K_VAR: if (!t->u.c.b) return t; break;
    default: break;
  }
  Term *r;
  if (tfind(&whnfE, &whnfC, t->id, &r)) { cWhnf.h++; return r; }
  cWhnf.m++;
  bool cheap0 = cheapProj; cheapProj = false;
  size_t m = smark();
  TVec trail = {0};
  if (derivation_on) tv_push(&trail, t);
  Term *u = t;
  for (;;) {
    Term *t1 = whnfCore(u);
    inheritTy(u, t1);
    /* a step reached a term whose whnf is known: its result (and fact) are reused */
    if (t1 != t && whnfMid() && tfind(&whnfE, &whnfC, t1->id, &r)) {
      cWhnf.h++;
      if (derivation_on) { tv_push(&trail, t1); if (r != t1) tv_push(&trail, r); }
      break;
    }
    Term *x = reduceNat(t1);
    if (x) { inheritTy(t1, x); if (derivation_on) { tv_push(&trail, t1); tv_push(&trail, x); } u = x; continue; }
    if (traceOn > 0) { traceL = t; traceR = NULL; traceWhy = "whnf"; }
    x = unfold(t1);
    if (x) { if (derivation_on) { tv_push(&trail, t1); tv_push(&trail, x); } u = x; continue; }
    if (derivation_on) tv_push(&trail, t1);
    r = t1; break;
  }
  if (derivation_on) derivation_chain(trail.v, trail.n);
  srelease(m);
  tstore(&whnfE, &whnfC, isEnv(t), t->id, r);
  cheapProj = cheap0;
  return r;
}

/* ---------------- definitional equality ---------------- */
static bool defeqCore(Term *t, Term *s);
static bool defeqCore1(Term *t, Term *s);
static int stepCached(Term *t, Term *s);
static Term *unfoldProjApp(Term *t);
static bool ok0(const char *rule, Term *t, Term *s) { if (derivation_on) derivation_eq(rule, t, s, NULL, 0, NULL, 0, NULL, 0); return true; }
static bool okP(const char *rule, Term *t, Term *s, IVec *P) { if (derivation_on) derivation_eq(rule, t, s, P->v, P->n, NULL, 0, NULL, 0); return true; }
static bool okVia(Term *a, Term *b, Term *a1, Term *b1) { derivation_via(a, b, a1, b1); return true; }

extern bool g_ctrace;
/* conversions under way, with a derivation or EXPOUND_STAGE_NEED (EXPOUND_DERIVATION_CYCLE=0: off): unfolding asks for
   the typing facts of the arguments, and an argument's typing can rest on a conversion between
   its inferred type and the domain that unfolds the same definition again, the argument inside
   it (a class instance in its own type's parameters): the conversion would come back to itself
   without end. A pair met again while it is under way fails on that path, which another route
   (unfolding instead of comparing arguments) can take; a failure below such a cut is not kept.
   By pair of nodes; the frames a longjmp left are dropped when met, all at a declaration */
static TLS IMap cycM; static TLS bool cycInit = false;
typedef struct { IMap m; uint64_t cuts; int rec; } CycScope;
static TLS int recDepth;
static TLS struct { uint64_t key; char *sp; } cycS[1 << 16];
static TLS int nCyc;
static int cycleOn(void) { static int e = -1; if (e < 0) { const char *c = getenv("EXPOUND_DERIVATION_CYCLE"); e = c ? atoi(c) != 0 : 1; } return e; }
static void cycPop(char *here) {
  while (nCyc > 0 && cycS[nCyc - 1].sp <= here) {
    uint64_t v = 0; nCyc--;
    if (im_find(&cycM, cycS[nCyc].key, &v) && v > 0) im_update(&cycM, cycS[nCyc].key, v - 1);
  }
}
static void cycReset(void) { if (cycInit) im_clear(&cycM); nCyc = 0; }
int tc_cycDepth(void) { return nCyc; }
void tc_cycRestore(int k) {
  while (nCyc > k) {
    uint64_t v = 0; nCyc--;
    if (im_find(&cycM, cycS[nCyc].key, &v) && v > 0) im_update(&cycM, cycS[nCyc].key, v - 1);
  }
}
/* a question of its own, whose answer is kept for all (a constant's level theorem, stages.c): the conversions under way
   outside do not count in it, nor its cuts outside. A constant is asked for once, so this ends too */
void tc_cycOpen(CycScope *c) { if (!cycInit) { im_init(&cycM, 4096); cycInit = true; } c->m = cycM; c->cuts = cycCuts; c->rec = recDepth; recDepth = 0; im_init(&cycM, 256); }
void tc_cycClose(CycScope *c) { im_free(&cycM); cycM = c->m; cycCuts = c->cuts; recDepth = c->rec; }
static bool defeqCore(Term *t, Term *s);
/* defeqCore, the pair marked as under way; false at once if it is already */
static bool defeqCycle(Term *t, Term *s, bool *cut) {
  if (!(derivation_on || stage_need()) || !cycleOn()) return defeqCore(t, s);
  if (!cycInit) { im_init(&cycM, 4096); cycInit = true; }
  char here;
  cycPop(&here);
  uint64_t key = pair_key(t->id < s->id ? t->id : s->id, t->id < s->id ? s->id : t->id), v = 0;
  if (im_find(&cycM, key, &v) && v > 0) { cycCuts++; *cut = true; return false; }
  uint64_t c0 = cycCuts;
  int k = nCyc;
  if (k < (1 << 16)) { cycS[k].key = key; cycS[k].sp = &here; nCyc = k + 1; im_update(&cycM, key, v + 1); }
  bool b = defeqCore(t, s);
  if (k < (1 << 16)) { nCyc = k; im_update(&cycM, key, v); }
  if (cycCuts != c0) *cut = true;
  return b;
}
static bool defeq0(Term *t, Term *s) {
  if (g_ctrace) printf("DEFEQ %u %u\n", t->id, s->id);
  if (t == s) return true;
  if (t->kind == K_SORT && s->kind == K_SORT) return lv_eq(t->u.l, s->u.l) && ok0("sort", t, s);
  if (t->kind == K_LIT && s->kind == K_LIT) return mpz_cmp(t->u.n, s->u.n) == 0;
  uint32_t rt = repAll(t->id), rs = repAll(s->id);
  if (rt == rs && derivation_sameClass(t, s, ufParent)) { cDefeq.h++; return true; }
  bool cut = false;
  if (rt == rs) return defeqCycle(t, s, &cut);
  uint64_t key = pair_key(rt < rs ? rt : rs, rt < rs ? rs : rt), v;
  if ((!g_worker && im_find(&defeqE, key, &v)) || im_find(&defeqC, key, &v)) { cDefeq.h++; return v != 0; }
  cDefeq.m++;
  /* EXPOUND_DEFEQ_COST=<n> (development): each conversion whose check made more than n nodes,
     with its depth among such checks, printed when it ends */
  static long costMin = -2; static TLS int costDepth = 0;
  if (costMin == -2) { const char *c = getenv("EXPOUND_DEFEQ_COST"); costMin = c ? atol(c) : -1; }
  long n0 = cfg.declNodes; costDepth++;
  bool b = defeqCycle(t, s, &cut);
  costDepth--;
  if (costMin >= 0 && cfg.declNodes - n0 > costMin) {
    printf("  [cost] d%d %ld nodes %s: ", costDepth, cfg.declNodes - n0, b ? "eq" : "ne"); ppTerm(t, 7);
    printf("\n           =?= "); ppTerm(s, 7); printf("\n");
  }
  if (b) {
    if (envMode(isEnv(t) && isEnv(s)) && ufC.cnt == 0) {
      uint32_t a = repE(t->id), c = repE(s->id);
      if (a != c) { derivation_link(a, t, s, ufParent); im_insert(&ufE, a, c); }
    } else {
      uint32_t a = repAll(t->id), c = repAll(s->id);
      if (a != c) { derivation_link(a, t, s, ufParent); im_insert(&ufC, a, c); }
    }
  } else if (!cut) {
    if (envMode(isEnv(t) && isEnv(s))) im_insert(&defeqE, key, 0); else im_insert(&defeqC, key, 0);
  }
  return b;
}
bool defeq(Term *t, Term *s) { return defeq0(t, s); }

static bool binderEq(Term *t, Term *v1, Term *b1, Term *s, Term *v2, Term *b2) {
  if (!defeq(varTy(v1), varTy(v2))) return false;
  Term *x, *c1, *c2;
  if (v1 == v2) { x = v1; c1 = b1; c2 = b2; }
  else if (!fvs_member(varId(v1), s->fvs)) { x = v1; c1 = b1; c2 = inst1(b2, v2, v1); }
  else { x = mkVar(freshId(), varTy(v1), NULL); c1 = inst1(b1, v1, x); c2 = inst1(b2, v2, x); }
  if (!defeq(c1, c2)) return false;
  if (derivation_on) {
    int p[2]; p[0] = derivation_get(varTy(v1), varTy(v2)); p[1] = derivation_get(c1, c2);
    derivation_eq("binder", t, s, p, 2, &x, 1, NULL, 0);
  }
  return true;
}
/* -1: no answer */
static int quick(Term *t, Term *s) {
  if (t->kind == K_SORT && s->kind == K_SORT) return lv_eq(t->u.l, s->u.l) && ok0("sort", t, s);
  if (t->kind == K_LIT && s->kind == K_LIT) return mpz_cmp(t->u.n, s->u.n) == 0;
  if ((t->kind == K_LAM && s->kind == K_LAM) || (t->kind == K_PI && s->kind == K_PI))
    return binderEq(t, t->u.c.a, t->u.c.b, s, s->u.c.a, s->u.c.b);
  return -1;
}
static bool lazyDelta(Term *t, Term *s);
static bool defeqCore(Term *t, Term *s) {
  tick();
  int q = quick(t, s);
  if (q >= 0) return q;
  bool cheap0 = cheapProj; cheapProj = false;   /* a conversion inside a cheap whnfCore is its own */
  bool b0 = defeqCore1(t, s);
  cheapProj = cheap0;
  return b0;
}
static bool defeqCore1(Term *t, Term *s) {
  Term *ty = tyOf(t);
  if (isProp(ty)) {
    /* two proofs that the derivation reads as 0: the same value whatever they prove, and a
       replay takes an equation between two such nodes without premises. Their types are not
       compared (the terms were checked by Lean; a derivation needs only what holds of the
       values), nor typed: for a structure's proof fields that was most of a conversion's cost
       (20x the nodes of the check without a derivation). EXPOUND_PIRR_FULL=1: as before */
    static int full = -1; if (full < 0) full = getenv("EXPOUND_PIRR_FULL") ? 1 : 0;
    if (derivation_on && !full && derivation_isZeroProof(t) && derivation_isZeroProof(s)) return ok0("pirr", t, s);
    Term *ts = tyOf(s);
    if (!defeq(ty, ts)) return false;
    if (derivation_on) {
      size_t m = smark(); IVec P = {0};
      iv_push(&P, derivation_get(ty, tyOf(s))); iv_push(&P, tyFact(t)); iv_push(&P, tyFact(s));
      iv_push(&P, tyFact(ty)); iv_push(&P, whnfFact(tyOf(ty)));
      okP("pirr", t, s, &P); srelease(m);
    }
    return true;
  }
  Term *t1 = whnfCoreK(t), *s1 = whnfCoreK(s);
  if (t1 != t || s1 != s) {
    bool b;
    if (t1 == s1) b = true;
    else { int q2 = quick(t1, s1); if (q2 < 0) q2 = stepCached(t1, s1); b = q2 >= 0 ? q2 : lazyDelta(t1, s1); }
    return b && okVia(t, s, t1, s1);
  }
  return lazyDelta(t1, s1);
}
/* as Lean's quick_is_def_eq after a lazy delta step: the pair looked up among the conversions
   known (the union-find of equal terms, the failures); -1 unknown. EXPOUND_STEP_CACHE=0: off */
static int stepCached(Term *t, Term *s) {
  static int on = -1; if (on < 0) { const char *e = getenv("EXPOUND_STEP_CACHE"); on = e ? atoi(e) != 0 : 1; }
  if (!on) return -1;
  uint32_t rt = repAll(t->id), rs = repAll(s->id);
  if (rt == rs) { if (derivation_sameClass(t, s, ufParent)) { cDefeq.h++; return 1; } return -1; }
  uint64_t key = pair_key(rt < rs ? rt : rs, rt < rs ? rs : rt), v;
  if ((!g_worker && im_find(&defeqE, key, &v)) || im_find(&defeqC, key, &v)) { cDefeq.h++; return v != 0; }
  return -1;
}
static bool step(Term *t, Term *s) {
  Term *t1 = whnfCoreK(t), *s1 = whnfCoreK(s);
  bool b;
  if (t1 == s1) b = true;
  else { int q = quick(t1, s1); if (q < 0) q = stepCached(t1, s1); b = q >= 0 ? q : lazyDelta(t1, s1); }
  return b && okVia(t, s, t1, s1);
}
/* the inspected arguments of two applications of one abbreviation look alike: the same head and the same free
   variables, as when only the path to an instance differs. Then all arguments are compared before both sides are
   unfolded; Lean's kernel unfolds abbreviations at once. EXPOUND_ARGS_RULE=near (the default); table: only if
   the two are the same or known equal; all: always; lean: never */
static bool argsNear(Term *a, Term *b) {
  Term *f = headOf(a), *g = headOf(b);
  return f->kind == g->kind && f->x == g->x && fvs_equal(a->fvs, b->fvs);
}
static bool argsFirst(int h, Term *t, Term *s) {
  if (h < abbrevHeight || cfg.abbrevArgs) return true;
  if (cfg.argsRule == 1) return false;
  if (cfg.argsRule == 2) return true;
  Term *hd = headOf(t);
  if (hd->kind != K_CONST) return true;
  int c = hd->x;
  uint64_t v;
  bool r;
  size_t m = smark();
  if (cfg.instArgsSameFvs && im_find(&classProjs, (uint64_t)c, &v)) {
    int j = (int)v;
    Spine xs = spine(t), ys = spine(s);
    r = xs.n <= j || ys.n <= j || fvs_equal(xs.args[j]->fvs, ys.args[j]->fvs);
  } else if (!im_find(&inspects, (uint64_t)c, &v)) r = true;
  else {
    int k = (int)(int64_t)v;
    if (k < 0) r = false;
    else {
      Spine xs = spine(t), ys = spine(s);
      if (xs.n <= k || ys.n <= k) r = true;
      else { Term *a = xs.args[k], *b = ys.args[k]; r = a == b || repAll(a->id) == repAll(b->id) || (cfg.argsRule == 3 && argsNear(a, b)); }
    }
  }
  srelease(m);
  return r;
}
static bool levelsEq(LevelList *a, LevelList *b) {
  int n = a->n < b->n ? a->n : b->n;
  for (int i = 0; i < n; i++) if (!lv_eq(a->l[i], b->l[i])) return false;
  return a->n == b->n;
}
/* ---- the same constant at levels that differ in places its value does not depend on (stages.c) ---- */
/* the constant whose theorem is being checked, a structure's type, constructor or recursor (the model's own types
   have axioms): t and s, equal arguments, equal by their values: rule stageEq. Premises: the memberships of t's
   arguments, those of s's, and for the type the equations of its fields' types, one variable each (aux) */
static bool stageBase(Term *t, Term *s, Spine xs, Spine ys) {
  CDecl *d = lookup(xs.h->x);
  CDecl *id = d->kind == C_IND ? d : d->kind == C_CTOR ? lookup(d->ind) : d->kind == C_REC && d->recInd >= 0 ? lookup(d->recInd) : NULL;
  if (!id || id->nctors != 1 || id->ni != 0 || id->isRec) return false;
  int full = d->kind == C_IND ? d->np : d->kind == C_CTOR ? d->np + d->nf : d->np + d->nmot + d->nmin + 1;
  if (xs.n != full) return false;
  TVec aux = {0}; IVec F = {0};
  if (d->kind == C_IND) {
    Term *a = tyOf(mkConst(d->ctors[0], xs.h->u.ls)), *b = tyOf(mkConst(d->ctors[0], ys.h->u.ls));
    for (int j = 0; j < d->np; j++) { a = inst1(a->u.c.b, a->u.c.a, xs.args[j]); b = inst1(b->u.c.b, b->u.c.a, ys.args[j]); }
    while (a->kind == K_PI && b->kind == K_PI) {
      Term *A = varTy(a->u.c.a), *B = varTy(b->u.c.a);
      if (!defeq(A, B)) return false;
      if (derivation_on) iv_push(&F, derivation_get(A, B));
      Term *x = mkVar(freshId(), A, NULL); if (derivation_on) tv_push(&aux, x);
      a = inst1(a->u.c.b, a->u.c.a, x); b = inst1(b->u.c.b, b->u.c.a, x);
    }
    if (a->kind == K_PI || b->kind == K_PI) return false;
  }
  if (derivation_on) {
    IVec P = {0};
    iv_cat(&P, constMems(xs.h, xs.args, xs.n)); iv_cat(&P, constMems(ys.h, ys.args, ys.n)); iv_cat(&P, F);
    int nums[1] = { xs.n };
    derivation_eq("stageEq", t, s, P.v, P.n, aux.v, aux.n, nums, 1);
  }
  return true;
}
/* t = c.{us} xs taken to c.{max us vs} xs by c's theorem; t itself if vs <= us at the cumulative places */
static Term *stageLift(Term *t, Spine xs, LevelList *vs) {
  int c = xs.h->x, n = xs.h->u.ls->n; bool up = false;
  Level **l = salloc((2 * n + 1) * sizeof(Level *)); int k = n;
  for (int i = 0; i < n; i++) {
    l[i] = xs.h->u.ls->l[i];
    if (stage_place(c, i)) { l[k++] = vs->l[i]; if (!lv_leq(vs->l[i], l[i])) up = true; }
  }
  if (!up) return t;
  Term *thm = mkConst(stage_thm(c), ll_intern(l, k));
  int a = stage_arity(c);
  Term *T = tyOf(thm); for (int j = 0; j < a; j++) T = inst1(T->u.c.b, T->u.c.a, xs.args[j]);
  Spine e = spine(T);   /* Eq T l r */
  IVec P = {0}; iv_push(&P, tyFact(thm)); iv_cat(&P, constMems(thm, xs.args, a));
  int nums[1] = { a };
  Term *r = e.args[2];
  derivation_eq("thmEq", e.args[1], r, P.v, P.n, &thm, 1, nums, 1);
  if (a == xs.n) { if (e.args[1] != t) derivation_via(t, r, e.args[1], r); return r; }
  IVec Q = {0}; iv_push(&Q, derivation_get(e.args[1], r));
  for (int j = a; j < xs.n; j++) { r = mkApp(r, xs.args[j]); iv_push(&Q, derivation_refl(xs.args[j])); }
  okP("congApp", t, r, &Q);
  return r;
}
/* the arguments are equal; lev as stage_levels gives it */
static bool stageEqual(int lev, Term *t, Term *s, Spine xs, Spine ys) {
  if (lev == 2) return stageBase(t, s, xs, ys);
  if (!derivation_on || stage_need()) return true;
  Term *t1 = stageLift(t, xs, ys.h->u.ls), *s1 = stageLift(s, ys, xs.h->u.ls);
  Term *h = headOf(t1), *g = headOf(s1);
  if (t1 != s1) {
    if (h != g) ok0("levels", h, g);
    IVec P = {0}; iv_push(&P, derivation_get(h, g));
    for (int j = 0; j < xs.n; j++) iv_push(&P, derivation_get(xs.args[j], ys.args[j]));
    okP("congApp", t1, s1, &P);
  }
  if (t1 != t || s1 != s) derivation_via(t, s, t1, s1);
  return true;
}
/* a structure's type at two lists of levels, without a theorem for them (its arguments are of a type that grows with the
   level: morphisms of modules): equal if the types of the fields are, at each side's own arguments; rule stageEq too */
static bool stageStruct(Spine xs, Spine ys) {
  if (!stagesOn() || xs.h->kind != K_CONST || ys.h->kind != K_CONST || xs.h->x != ys.h->x || xs.n != ys.n || levelsEq(xs.h->u.ls, ys.h->u.ls)) return false;
  CDecl *d = lookup(xs.h->x);
  return d && d->kind == C_IND && d->nctors == 1 && d->ni == 0 && !d->isRec && xs.n == d->np;
}
static bool stageHeads(Spine xs, Spine ys, int *lev) {
  *lev = 0;
  if (!stagesOn() || xs.h == ys.h || xs.h->kind != K_CONST || ys.h->kind != K_CONST || xs.h->x != ys.h->x || xs.n != ys.n || levelsEq(xs.h->u.ls, ys.h->u.ls)) return false;
  *lev = stage_levels(xs.h->x, xs.n, xs.h->u.ls, ys.h->u.ls);
  return *lev != 0;
}
/* ---- a recursor at two motives (stage model) ----
   t = rec.{w1 us1} ps1 C1 ms1 is x, s = rec.{w2 us2} ps2 C2 ms2 is x with C1 .. a subset of C2 .. (Option, List.below: a type
   made by recursion into a sort, at two stages of it). The two are equal by induction on x: a proof term of
     @Eq (C2 is x) t s
   by the recursor itself, its motive that equation, each minor premise by Eq.refl after a step at both sides
   and by the equations of the recursive arguments (Eq.rec; funext below binders). An ordinary term, whose typing gives
   the equation (rule thmEq with no arguments). NULL: not of the kind, or a step fails */
static Term *mkEq(Level *w, Term *T, Term *a, Term *b) { LevelList *l = ll_intern(&w, 1); return mkApp(mkApp(mkApp(mkConst(name_intern("Eq"), l), T), a), b); }
static Term *mkEqRefl(Level *w, Term *T, Term *a) { LevelList *l = ll_intern(&w, 1); return mkApp(mkApp(mkConst(name_intern("Eq.refl"), l), T), a); }
static Term *headPis(Term *t) { while (t->kind == K_PI) t = t->u.c.b; return headOf(t); }
/* how deep one recursor's minor premise may hold the next: a type of n constructors is a case distinction n - 1 deep. A setting
   (EXPOUND_REC_DEPTH), since both directions are tried at each depth */
static TLS int recDepth = 0;
static void recDepthReset(void) { recDepth = 0; }   /* a stop's longjmp leaves it as it was then */
static int recDepthMax(void) { static int m = -1; if (m < 0) { const char *e = getenv("EXPOUND_REC_DEPTH"); m = e ? atoi(e) : 64; } return m; }
static Term *stageRec(Spine xs, Spine ys, int k) {
  CDecl *d = lookup(xs.h->x);
  int np = d->np, nm = d->nmin, ni = d->ni;
  if (d->nmot != 1 || xs.h->u.ls->n != ys.h->u.ls->n || xs.h->u.ls->n == 0 || recDepth > recDepthMax()) return NULL;
  int nEq = name_intern("Eq"), nRefl = name_intern("Eq.refl"), nEqRec = name_intern("Eq.rec"), nFunext = name_intern("funext");
  if (!lookup(nEq) || !lookup(nRefl) || !lookup(nEqRec)) return NULL;
  CDecl *id = d->recInd >= 0 ? lookup(d->recInd) : NULL;
  if (xs.h->u.ls->n != (id ? id->nlps : d->nlps - 1) + 1) return NULL;   /* no motive level: proofs */
  int nl = xs.h->u.ls->n; Level **l0 = salloc(nl * sizeof(Level *)); for (int i = 0; i < nl; i++) l0[i] = xs.h->u.ls->l[i];
  l0[0] = lv_zero; Level *w2 = ys.h->u.ls->l[0];
  Term *rec0 = mkConst(xs.h->x, ll_intern(l0, nl)), *R1 = mkApps(xs.h, xs.args, np + 1 + nm), *R2 = mkApps(ys.h, ys.args, np + 1 + nm);
  Term *C1 = xs.args[np], *C2 = ys.args[np];
  bool K = xs.h->x == nEqRec;
  /* the motive: fun is x => @Eq (C2 is x) (R1 is x) (R2 is x) */
  Term *T = tyOf(rec0); for (int j = 0; j < np; j++) { T = whnf(T); if (T->kind != K_PI) return NULL; T = inst1(T->u.c.b, T->u.c.a, xs.args[j]); }
  T = whnf(T); if (T->kind != K_PI) return NULL;
  Term *mv = mkVar(freshId(), varTy(T->u.c.a), NULL), *D = varTy(T->u.c.a), *minorsT = inst1(T->u.c.b, T->u.c.a, mv);
  Term **bs = salloc((ni + 1) * sizeof(Term *)); Term *c1 = C1, *c2 = C2, *a1 = R1, *a2 = R2;
  for (int j = 0; j <= ni; j++) {
    D = whnf(D); if (D->kind != K_PI) return NULL;
    Term *v = mkVar(freshId(), varTy(D->u.c.a), NULL); bs[j] = v; D = inst1(D->u.c.b, D->u.c.a, v);
    Term *v2 = v;
    if (K && j == ni) {
      /* the second equation is at another type: its proof from the first, by Eq.rec */
      Term *A1 = xs.args[0], *A2 = ys.args[0], *a = xs.args[1]; Level *u1 = xs.h->u.ls->l[1], *u2 = ys.h->u.ls->l[1];
      if (A1 != A2 || !lv_eq(u1, u2)) {
        Level *lz[2] = { lv_zero, u1 };
        Term *y = mkVar(freshId(), A1, NULL), *h = mkVar(freshId(), mkEq(u1, A1, a, y), NULL);
        Term *q = mkConst(nEqRec, ll_intern(lz, 2));
        q = mkApp(mkApp(mkApp(q, A1), a), mkLam(y, mkLam(h, mkEq(u2, A2, a, y))));
        v2 = mkApp(mkApp(mkApp(q, mkEqRefl(u2, A2, a)), bs[0]), v);
      }
    }
    c1 = mkApp(c1, v); c2 = mkApp(c2, v2); a1 = mkApp(a1, v); a2 = mkApp(a2, v2);
  }
  if (!subtypeT(whnfCore(c1), whnfCore(c2))) return NULL;
  Term *E0 = mkEq(w2, c2, a1, a2), *M = E0;
  for (int j = ni; j >= 0; j--) M = mkLam(bs[j], M);
  Term *p = rec0; for (int j = 0; j < np; j++) p = mkApp(p, xs.args[j]);
  p = mkApp(p, M);
  for (int q = 0; q < nm; q++) {
    minorsT = whnfCore(minorsT); if (minorsT->kind != K_PI) return NULL;
    Term *B = varTy(minorsT->u.c.a);
    TVec bv = {0}, fx = {0}, r1 = {0}, r2 = {0}, hy = {0};   /* binders; the minor's arguments: R1's values, R2's; the equations */
    while (B->kind == K_PI) {
      Term *ty = varTy(B->u.c.a);
      if (headPis(ty) == mv) {
        TVec in = {0}; Term *y = ty;
        while (y->kind == K_PI) { Term *z = mkVar(freshId(), varTy(y->u.c.a), NULL); tv_push(&in, z); y = inst1(y->u.c.b, y->u.c.a, z); }
        Spine ms = spine(y);
        Term *x1 = mkApps(R1, ms.args, ms.n), *x2 = mkApps(R2, ms.args, ms.n), *cc = mkApps(C2, ms.args, ms.n);
        Term *h = mkVar(freshId(), inst1(ty, mv, M), NULL), *hp = h;
        for (int j = 0; j < in.n; j++) hp = mkApp(hp, in.v[j]);
        Level *w = w2;
        for (int j = in.n - 1; j >= 0; j--) {
          if (!lookup(nFunext)) return NULL;
          Term *z = in.v[j]; Level *lu[2] = { sortOf(tyOf(varTy(z))), w };
          Term *bz = mkLam(z, cc), *g1 = mkLam(z, x1), *g2 = mkLam(z, x2);
          hp = mkApp(mkApp(mkApp(mkApp(mkApp(mkConst(nFunext, ll_intern(lu, 2)), varTy(z)), bz), g1), g2), mkLam(z, hp));
          cc = mkPi(z, cc); x1 = g1; x2 = g2; w = sortOf(tyOf(cc));
        }
        tv_push(&bv, h); tv_push(&fx, NULL); tv_push(&r1, x1); tv_push(&r2, x2); tv_push(&hy, hp);
        B = inst1(B->u.c.b, B->u.c.a, h);
      } else {
        Term *v = mkVar(freshId(), ty, NULL);
        tv_push(&bv, v); tv_push(&fx, v); tv_push(&r1, v); tv_push(&r2, v); tv_push(&hy, NULL);
        B = inst1(B->u.c.b, B->u.c.a, v);
      }
    }
    Spine ms = spine(B); if (ms.h != mv) return NULL;
    /* the second motive takes the equation at its own type (as v2 above) */
    if (K && ms.n == 2 && (xs.args[0] != ys.args[0] || !lv_eq(xs.h->u.ls->l[1], ys.h->u.ls->l[1]))) ms.args[1] = mkEqRefl(ys.h->u.ls->l[1], ys.args[0], xs.args[1]);
    Term *cc = mkApps(C2, ms.args, ms.n), *l = mkApps(xs.args[np + 1 + q], r1.v, r1.n), *r = mkApps(ys.args[np + 1 + q], r1.v, r1.n);
    if (!defeq(l, r)) return NULL;
    /* from r at R1's values to r at R2's, one recursive argument after the other */
    Term *pf = mkEqRefl(w2, cc, r);
    TVec cur = {0}; for (int j = 0; j < r1.n; j++) tv_push(&cur, r1.v[j]);
    for (int j = 0; j < r1.n; j++) {
      if (!hy.v[j]) continue;
      Spine e = spine(whnf(tyOf(hy.v[j]))); if (e.n != 3) return NULL;
      Term *A = e.args[0]; Level *w = e.h->u.ls->l[0];
      Term *y = mkVar(freshId(), A, NULL), *h = mkVar(freshId(), mkEq(w, A, r1.v[j], y), NULL);
      cur.v[j] = y; Term *mo = mkLam(y, mkLam(h, mkEq(w2, cc, l, mkApps(ys.args[np + 1 + q], cur.v, cur.n)))); cur.v[j] = r2.v[j];
      Level *lz[2] = { lv_zero, w };
      pf = mkApps(mkConst(nEqRec, ll_intern(lz, 2)), (Term *[]){ A, r1.v[j], mo, pf, r2.v[j], hy.v[j] }, 6);
    }
    for (int j = bv.n - 1; j >= 0; j--) pf = mkLam(bv.v[j], pf);
    p = mkApp(p, pf);
    minorsT = inst1(minorsT->u.c.b, minorsT->u.c.a, pf);
  }
  Term *E = E0; for (int j = 0; j <= ni; j++) { E = inst1(E, bs[j], xs.args[np + 1 + nm + j]); p = mkApp(p, xs.args[np + 1 + nm + j]); }
  (void)k;
  Term *h = mkVar(freshId(), E, NULL);
  return mkApp(mkLam(h, h), p);   /* its type is the equation as it stands */
}
static bool stageRecEq(Term *t, Term *s) {
  if (!stagesOn()) return false;
  size_t m = smark(); bool r = false;
  Spine xs = spine(t), ys = spine(s);
  CDecl *d = xs.h->kind == K_CONST && ys.h->kind == K_CONST && xs.h->x == ys.h->x && xs.n == ys.n ? lookup(xs.h->x) : NULL;
  if (d && d->kind == C_REC && d->nmot == 1) {
    int k = d->np + 1 + d->nmin + d->ni + 1;
    bool K = strcmp(name_str(xs.h->x), "Eq.rec") == 0;
    if (xs.n >= k) {
      r = xs.args[d->np] != ys.args[d->np];
      for (int j = K ? 1 : 0; r && j < d->np; j++) r = defeq(xs.args[j], ys.args[j]);
      for (int j = d->np + 1 + d->nmin; r && j < xs.n; j++) r = (K && j == k - 1) || defeq(xs.args[j], ys.args[j]);
      if (r) {
        recDepth++;
        Term *p = stageRec(xs, ys, k); bool back = false;
        if (!p) { p = stageRec(ys, xs, k); back = true; }
        recDepth--;
        r = p != NULL;
        if (r && derivation_on) {
          Spine e = spine(tyOf(p)); int q = tyFact(p), nums[1] = { 0 };
          Term *l = e.args[1], *g = e.args[2];   /* rec1 .. is x, rec2 .. is x */
          derivation_eq("thmEq", l, g, &q, 1, &p, 1, nums, 1);
          /* the sides as they are: the other one has its own indices and major premise */
          Spine zs = back ? xs : ys; Term *o = back ? t : s, *mine = back ? s : t; (void)mine;
          for (int j = k; j < xs.n; j++) { l = mkApp(l, (back ? ys : xs).args[j]); }
          IVec P = {0}; Spine gs = spine(g); iv_push(&P, derivation_refl(gs.h));
          for (int j = 0; j < k; j++) { if (gs.args[j] != zs.args[j] && !defeq(gs.args[j], zs.args[j])) { srelease(m); return false; } iv_push(&P, derivation_get(gs.args[j], zs.args[j])); }
          Term *ok = zs.h; for (int j = 0; j < k; j++) ok = mkApp(ok, zs.args[j]);
          if (g != ok) okP("congApp", g, ok, &P);
          Term *lk = e.args[1]; if (g != ok) derivation_via(lk, ok, lk, g);
          if (xs.n > k) {
            IVec Q = {0}; iv_push(&Q, derivation_get(lk, ok));
            for (int j = k; j < xs.n; j++) iv_push(&Q, derivation_get((back ? ys : xs).args[j], zs.args[j]));
            okP("congApp", l, o, &Q);
          }
        }
      }
    }
  }
  srelease(m); return r;
}
/* False.rec C1 h .. and False.rec C2 h ..: equal, since h proves anything, the equation too (functions out of an empty
   type, whose results' types have different levels). It needs a type for both sides: C1 h in C2 h or the other way.
   False.rec is a definition in the model's own part, so stageRecEq does not see it */
static bool falseRecEq(Term *t, Term *s) {
  static int nF = -1; if (nF < 0) nF = name_intern("False.rec");
  if (!stagesOn() || headOf(t)->kind != K_CONST || headOf(t)->x != nF || headOf(s)->kind != K_CONST || headOf(s)->x != nF) return false;
  if (!lookup(name_intern("Eq"))) return false;
  size_t m = smark(); Spine xs = spine(t), ys = spine(s);
  bool r = xs.n == ys.n && xs.n >= 2 && xs.h->u.ls->n == 1;
  for (int j = 1; r && j < xs.n; j++) r = defeq(xs.args[j], ys.args[j]);
  if (r) {
    Term *h = xs.args[1], *c1 = mkApp(xs.args[0], h), *c2 = mkApp(ys.args[0], h);
    bool fwd = subtypeT(whnfCore(c1), whnfCore(c2));
    r = fwd || subtypeT(whnfCore(c2), whnfCore(c1));
    if (r && derivation_on) {
      Term *l = mkApps(xs.h, xs.args, 2), *g = mkApp(mkApp(ys.h, ys.args[0]), h), *a = fwd ? l : g, *b = fwd ? g : l;
      Term *E = mkEq((fwd ? ys : xs).h->u.ls->l[0], fwd ? c2 : c1, a, b), *x = mkVar(freshId(), tyOf(h), NULL), *y = mkVar(freshId(), E, NULL);
      Level *z = lv_zero;
      Term *p = mkApp(mkLam(y, y), mkApp(mkApp(mkConst(nF, ll_intern(&z, 1)), mkLam(x, E)), h));
      int q = tyFact(p), nums[1] = { 0 };
      derivation_eq("thmEq", a, b, &q, 1, &p, 1, nums, 1);
      Term *s2 = mkApps(ys.h, ys.args, 2);
      if (g != s2) {
        IVec P = {0}; iv_push(&P, derivation_refl(ys.h)); iv_push(&P, derivation_get(ys.args[0], ys.args[0])); iv_push(&P, derivation_get(h, ys.args[1]));
        okP("congApp", g, s2, &P); derivation_via(l, s2, l, g);
      }
      if (xs.n > 2) {
        IVec Q = {0}; iv_push(&Q, derivation_get(l, s2));
        for (int j = 2; j < xs.n; j++) iv_push(&Q, derivation_get(xs.args[j], ys.args[j]));
        okP("congApp", t, s, &Q);
      }
    }
  }
  srelease(m); return r;
}
static bool sameHeadArgs(Term *t, Term *s) {
  size_t m = smark();
  Spine xs = spine(t), ys = spine(s);
  bool r = false;
  if (xs.h->kind == K_CONST && ys.h->kind == K_CONST) {
    int lev; bool st = stageHeads(xs, ys, &lev);
    r = st || (xs.h->x == ys.h->x && xs.n == ys.n && levelsEq(xs.h->u.ls, ys.h->u.ls));
    for (int j = 0; r && j < xs.n; j++) r = defeq(xs.args[j], ys.args[j]);
    if (r && st) r = stageEqual(lev, t, s, xs, ys);
    else if (r && derivation_on) {
      ok0("levels", xs.h, ys.h);
      IVec P = {0};
      iv_push(&P, derivation_get(xs.h, ys.h));
      for (int j = 0; j < xs.n; j++) iv_push(&P, derivation_get(xs.args[j], ys.args[j]));
      okP("congApp", t, s, &P);
    }
  }
  srelease(m);
  return r;
}
static bool stepBoth(Term *t, Term *s) { Term *t2 = unfold(t); Term *s2 = unfold(s); return step(t2, s2) && okVia(t, s, t2, s2); }
static bool stepL(Term *t, Term *s) { Term *t2 = unfold(t); return step(t2, s) && okVia(t, s, t2, s); }
static bool stepR(Term *t, Term *s) { Term *s2 = unfold(s); return step(t, s2) && okVia(t, s, t, s2); }
static bool stuck(Term *t, Term *s);
/* stages: c was unfolded first, being the higher, and its body at two levels did not do. If d is an abbreviation for
   the same constant (outParam C at another level), d is unfolded alone and the two compared; swap: d is the left side */
static bool stageUnder(Term *c, Term *d, bool swap) {
  Term *d1 = unfold(d), *h = headOf(c), *k = headOf(whnfCore(d1));
  if (h->kind != K_CONST || k->kind != K_CONST || k->x != h->x) return false;
  return swap ? step(d1, c) && okVia(d, c, d1, c) : step(c, d1) && okVia(c, d, c, d1);
}
static bool lazyDelta(Term *t, Term *s) {
  Term *x = reduceNat(t);
  if (x) return defeq(x, s) && okVia(t, s, x, s);
  x = reduceNat(s);
  if (x) return defeq(t, x) && okVia(t, s, t, x);
  int ht, hs;
  bool dt = deltaHeight(t, &ht), ds = deltaHeight(s, &hs);
  if (traceOn > 0) { traceL = t; traceR = s; traceWhy = "lazyDelta"; }
  if (!dt && !ds) return stuck(t, s);
  if (dt && !ds) { Term *s2 = unfoldProjApp(s); if (s2) return step(t, s2) && okVia(t, s, t, s2); return stepL(t, s); }
  if (!dt && ds) { Term *t2 = unfoldProjApp(t); if (t2) return step(t2, s) && okVia(t, s, t2, s); return stepR(t, s); }
  if (ht < hs) return stepR(t, s) || (stagesOn() && stageUnder(s, t, true));
  if (hs < ht) return stepL(t, s) || (stagesOn() && stageUnder(t, s, false));
  bool af = argsFirst(ht, t, s);
  if (af && sameHeadArgs(t, s)) return true;
  if (falseRecEq(t, s)) return true;
  if (stepBoth(t, s)) return true;
  if (!stagesOn()) return false;
  /* stages: two constants of the same height, unfolded together, and their bodies differ. The body of an abbreviation
     at two levels (Sum, a type made with Nat.rec) can ask for equal levels where the constant itself does not depend
     on them: its arguments are compared, and an abbreviation defined by the other constant is unfolded alone */
  Term *h1 = headOf(t), *h2 = headOf(s);
  if (h1->x == h2->x) return h1 != h2 && !af && sameHeadArgs(t, s);
  Term *s1 = unfold(s), *s2 = whnfCore(s1), *k2 = headOf(s2);
  if (k2->kind == K_CONST && k2->x == h1->x) return step(t, s1) && okVia(t, s, t, s1);
  Term *t1 = unfold(t), *t2 = whnfCore(t1), *k1 = headOf(t2);
  if (k1->kind == K_CONST && k1->x == h2->x) return step(t1, s) && okVia(t, s, t1, s);
  return false;
}
/* Lean's try_unfold_proj_app: a projection application (its head a projection) reduced with
   whnfCore, projections by whnf; NULL if that changes nothing. EXPOUND_PROJ_FIRST=0: off */
static int projFirstOn(void) { static int e = -1; if (e < 0) { const char *c = getenv("EXPOUND_PROJ_FIRST"); e = c ? atoi(c) != 0 : 1; } return e; }
static Term *unfoldProjApp(Term *t) {
  if (!projFirstOn() || headOf(t)->kind != K_PROJ) return NULL;
  Term *r = whnfCoreF(t);
  return r != t ? r : NULL;
}
Term *tc_unfold(Term *t) { return unfold(t); }
/* (fun x y => b) a c d as b[x := a, y := c] d; any other term itself */
Term *tc_headBeta(Term *t) {
  if (headOf(t)->kind != K_LAM || t->kind != K_APP) return t;
  size_t m = smark(); Spine s = spine(t); Term *r = beta(s.h, s.args, s.n); srelease(m); return r;
}
/* Lean's lazy_delta_proj_reduction for c.i =?= d.i: c and d unfolded lazily, step by step, until
   they are known equal, or neither unfolds; then, when both are constructor applications, their
   fields i compared, else c and d. EXPOUND_PROJ_LAZY=0: c =?= d at once */
static int projLazyOn(void) { static int e = -1; if (e < 0) { const char *c = getenv("EXPOUND_PROJ_LAZY"); e = c ? atoi(c) != 0 : 1; } return e; }
static bool projLazy(Term *t, Term *s) {
  int sn = t->u.pj.s, i = t->x;
  Term *c0 = t->u.pj.e, *d0 = s->u.pj.e, *c = c0, *d = d0;
  size_t m = smark();
  TVec ct = {0}, dt_ = {0};
  if (derivation_on) { tv_push(&ct, c); tv_push(&dt_, d); }
  int known = -1;
  for (;;) {
    if (c == d) { known = 1; break; }
    int q = quick(c, d); if (q < 0) q = stepCached(c, d);
    if (q >= 0) { known = q; break; }
    int hc, hd;
    bool dc = deltaHeight(c, &hc), dd = deltaHeight(d, &hd);
    Term *x;
    if (!dc && !dd) break;
    if (dc && !dd) {
      if ((x = unfoldProjApp(d))) { d = x; if (derivation_on) tv_push(&dt_, d); continue; }
      c = unfold(c); if (derivation_on) tv_push(&ct, c); x = whnfCoreK(c); if (x != c) { c = x; if (derivation_on) tv_push(&ct, c); }
    } else if (!dc && dd) {
      if ((x = unfoldProjApp(c))) { c = x; if (derivation_on) tv_push(&ct, c); continue; }
      d = unfold(d); if (derivation_on) tv_push(&dt_, d); x = whnfCoreK(d); if (x != d) { d = x; if (derivation_on) tv_push(&dt_, d); }
    } else if (hc != hd) {
      if (hc > hd) { c = unfold(c); if (derivation_on) tv_push(&ct, c); x = whnfCoreK(c); if (x != c) { c = x; if (derivation_on) tv_push(&ct, c); } }
      else { d = unfold(d); if (derivation_on) tv_push(&dt_, d); x = whnfCoreK(d); if (x != d) { d = x; if (derivation_on) tv_push(&dt_, d); } }
    } else {
      if (argsFirst(hc, c, d) && sameHeadArgs(c, d)) { known = 1; break; }
      c = unfold(c); if (derivation_on) tv_push(&ct, c); x = whnfCoreK(c); if (x != c) { c = x; if (derivation_on) tv_push(&ct, c); }
      d = unfold(d); if (derivation_on) tv_push(&dt_, d); x = whnfCoreK(d); if (x != d) { d = x; if (derivation_on) tv_push(&dt_, d); }
    }
  }
  if (derivation_on) { derivation_chain(ct.v, ct.n); derivation_chain(dt_.v, dt_.n); }
  bool r;
  if (known == 0) r = false;
  else if (known < 0 && projOfCtor(i, c) && projOfCtor(i, d)) {
    Term *p1 = mkProj(sn, i, c), *p2 = mkProj(sn, i, d);
    if (derivation_on) {
      int a = derivation_get(c0, c); derivation_eq("congProj", t, p1, &a, 1, NULL, 0, NULL, 0);
      int b = derivation_get(d0, d); derivation_eq("congProj", s, p2, &b, 1, NULL, 0, NULL, 0);
    }
    r = defeq(p1, p2) && okVia(t, s, p1, p2);
  } else {
    r = known == 1 || defeq(c, d);
    if (r && derivation_on) {
      derivation_via(c0, d0, c, d);
      int p = derivation_get(c0, d0); derivation_eq("congProj", t, s, &p, 1, NULL, 0, NULL, 0);
    }
  }
  srelease(m);
  return r;
}
static bool stuckWhnf(Term *t, Term *s);
static bool stuck(Term *t, Term *s) {
  if (t->kind == K_CONST && s->kind == K_CONST) {
    if (t->x == s->x && levelsEq(t->u.ls, s->u.ls) && ok0("levels", t, s)) return true;
    int lev; Spine xs = {0}, ys = {0}; xs.h = t; ys.h = s;
    if (stageHeads(xs, ys, &lev) && stageEqual(lev, t, s, xs, ys)) return true;
  } else if (t->kind == K_PROJ && s->kind == K_PROJ && t->x == s->x && t->u.pj.s == s->u.pj.s && projLazyOn()) {
    if (projLazy(t, s)) return true;
  } else if (t->kind == K_PROJ && s->kind == K_PROJ) {
    if (t->x == s->x && defeq(t->u.pj.e, s->u.pj.e)) {
      if (derivation_on) { int p = derivation_get(t->u.pj.e, s->u.pj.e); derivation_eq("congProj", t, s, &p, 1, NULL, 0, NULL, 0); }
      return true;
    }
  }
  Term *t2 = whnfCoreF(t), *s2 = whnfCoreF(s);
  if (t2 != t || s2 != s) return defeq(t2, s2) && okVia(t, s, t2, s2);
  return stuckWhnf(t, s);
}
static bool appEq(Term *t, Term *s) {
  if (t->kind != K_APP || s->kind != K_APP) return false;
  size_t m = smark();
  Spine xs = spine(t), ys = spine(s);
  int lev; bool st = stageHeads(xs, ys, &lev);
  if (!st && stageStruct(xs, ys)) { bool q = stageBase(t, s, xs, ys); srelease(m); return q; }
  /* a type, constructor or recursor with arguments missing: stageEta's. Its head alone would be given an argument there and come back here, without end */
  if (!st && xs.n == ys.n && xs.h != ys.h && xs.h->kind == K_CONST && ys.h->kind == K_CONST && xs.h->x == ys.h->x && stage_partial(xs.h->x, xs.n, xs.h->u.ls, ys.h->u.ls)) { srelease(m); return false; }
  bool r = xs.n == ys.n && (st || defeq(xs.h, ys.h));
  for (int j = 0; r && j < xs.n; j++) r = defeq(xs.args[j], ys.args[j]);
  if (r && st) r = stageEqual(lev, t, s, xs, ys);
  else if (r && derivation_on) {
    IVec P = {0};
    iv_push(&P, derivation_get(xs.h, ys.h));
    for (int j = 0; j < xs.n; j++) iv_push(&P, derivation_get(xs.args[j], ys.args[j]));
    okP("congApp", t, s, &P);
  }
  srelease(m);
  return r;
}
static bool etaExp(Term *t, Term *s) {
  if (t->kind != K_LAM || s->kind == K_LAM) return false;
  Term *v = t->u.c.a, *b = t->u.c.b;
  Term *ts = tyOf(s), *w0 = whnf(ts);
  if (w0->kind != K_PI) return false;
  Term *w = w0->u.c.a;
  if (!defeq(varTy(v), varTy(w))) return false;
  Term *x, *c, *sx;
  if (!fvs_member(varId(v), s->fvs)) { x = v; c = b; sx = mkApp(s, v); }
  else { x = mkVar(freshId(), varTy(v), NULL); c = inst1(b, v, x); sx = mkApp(s, x); }
  if (!defeq(c, sx)) return false;
  if (derivation_on) {
    int p[4]; p[0] = derivation_get(ts, w0); p[1] = derivation_get(varTy(v), varTy(w)); p[2] = derivation_get(c, sx);
    p[3] = tyFact(s);
    derivation_eq("eta", t, s, p, 4, &x, 1, NULL, 0);
  }
  return true;
}
/* a structure's type, constructor or recursor with some of its last arguments missing, at levels that its value does not depend on: both as functions of the
   next argument (rule eta twice), compared below the binder, where the constant's own theorem applies in the end */
static bool stageEta(Term *t, Term *s) {
  if (!stagesOn()) return false;
  Term *h = headOf(t), *g = headOf(s);
  if (h == g || h->kind != K_CONST || g->kind != K_CONST || h->x != g->x) return false;
  size_t m = smark(); Spine xs = spine(t), ys = spine(s);
  bool r = xs.n == ys.n && stage_partial(h->x, xs.n, h->u.ls, g->u.ls);
  for (int j = 0; r && j < xs.n; j++) r = defeq(xs.args[j], ys.args[j]);
  if (r) {
    Term *w = whnf(tyOf(t)); r = w->kind == K_PI;
    if (r) {
      Term *x = mkVar(freshId(), varTy(w->u.c.a), NULL), *t1 = mkLam(x, mkApp(t, x)), *s1 = mkLam(x, mkApp(s, x));
      r = etaExp(t1, t) && etaExp(s1, s) && defeq(t1, s1) && okVia(t, s, t1, s1);
    }
  }
  srelease(m); return r;
}
/* the arguments are in c's domains: at levels chosen for it these can be too small */
static bool argsFit(Term *c, Term **args, int n) {
  Term *f = tyOf(c); SigmaE *sig = salloc((n ? n : 1) * sizeof(SigmaE));
  for (int j = 0; j < n; j++, f = f->u.c.b) {
    if (f->kind != K_PI) return false;
    Term *v = f->u.c.a;
    if (!subtypeT(tyOf(args[j]), substMany(sig + (n - j), j, varTy(v)))) return false;
    sig[n - 1 - j].i = varId(v); sig[n - 1 - j].t = args[j];
  }
  return true;
}
/* C.{ls} xs == b, where only C at other levels unfolds to b: C.{ls} xs == C.{ls'} xs by C's theorem (_stage), and that
   one unfolds to b. The levels ls' are read off b's head: C's value has the same head, at levels p + k for parameters p of C */
static bool stageVia1(Term *a, Term *b) {
  Term *h = headOf(a);
  if (h->kind != K_CONST || h->u.ls->n == 0) return false;
  CDecl *d = lookup(h->x);
  if (!d || d->kind != C_DEF || !d->value || d->nlps != h->u.ls->n) return false;
  Term *v = d->value; while (v->kind == K_LAM) v = v->u.c.b;
  Term *wb = whnf(b), *g = headOf(v), *k = headOf(wb);
  if (g->kind != K_CONST || k->kind != K_CONST || g->x == h->x) return false;
  if (g->x != k->x) {   /* by way of another definition */
    Term *a1 = whnfCore(unfold(a));
    if (a1 == a || headOf(a1)->kind != K_CONST || headOf(a1)->x != g->x || !stageVia1(a1, b)) return false;
    if (derivation_on) { Term *ch[3] = {a, a1, b}; derivation_chain(ch, 3); }
    return true;
  }
  if (g->u.ls->n != k->u.ls->n) return false;
  size_t m = smark(); bool r;
  Level **ls = salloc(d->nlps * sizeof(Level *)); for (int j = 0; j < d->nlps; j++) ls[j] = h->u.ls->l[j];
  for (int i = 0; i < g->u.ls->n; i++) {
    Level *x = g->u.ls->l[i], *y = k->u.ls->l[i];
    while (x->kind == L_SUCC && y->kind == L_SUCC) { x = x->a; y = y->a; }
    if (x->kind != L_PARAM) continue;
    for (int j = 0; j < d->nlps; j++) if (d->lps[j] == x->p && !lv_eq(ls[j], y)) ls[j] = y;   /* the same levels: the two unfolded, where the conversion itself was cut short */
  }
  {
    Spine xs = spine(a); Term *c1 = mkConst(h->x, ll_intern(ls, d->nlps)), *a1 = mkApps(c1, xs.args, xs.n), *w1;
    r = (c1 == h || argsFit(c1, xs.args, xs.n)) && defeq(a, a1) && (defeq(w1 = whnf(a1), wb) || appEq(w1, wb));   /* by its parts too: the pair can be kept as unequal from a conversion cut short */
    if (r && derivation_on) { Term *ch[5] = {a, a1, w1, wb, b}; derivation_chain(ch, 5); }
  }
  srelease(m); return r;
}
bool stageVia(Term *a, Term *b) {
  static TLS int in = 0;   /* not inside itself */
  if (!stagesOn() || in) return false;
  bool r = false; Handler e; in = 1;
  if (TRY(e)) { r = stageVia1(a, b) || stageVia1(b, a); try_pop(&e); } else { in = 0; rethrow(); }
  in = 0; return r;
}
/* a, the projection k of t, in the type that it has where t is taken at the type ts, equal to its own by a theorem
   (the structure at other levels): the fields' types are then equal only as the two structures are, and no conversion
   shows it. Its typing, for this one use, into P with its type's inclusion in dom */
static bool projMemAt(Term *a, int k, Term *t, Term *ts, Term *dom, IVec *P) {
  Term *tt = tyOf(t); int ind = a->u.pj.s, i0, a0;
  if (tt == ts || defeq(tyOf(a), dom)) return false;
  i0 = tyFact(t); a0 = tyFact(a);
  int p[2] = { i0, derivation_get(tt, ts) }, i1;
  derivation_typing("tyconv", t, ts, p, 2); bool ok = derivation_tyKnown(t, &i1); derivation_tySet(t, i0);
  if (!ok) return false;
  IVec Q = {0}, st = {0};
  iv_push(&Q, i1); iv_push(&Q, whnfFact(ts));
  Spine s = spine(whnf(ts));
  iv_cat(&Q, constMems(s.h, s.args, s.n));
  Term *u = projTypeAt(ind, k, t, ts, &st); iv_cat(&Q, st);
  if (isProp(u)) { iv_push(&Q, tyFact(u)); iv_push(&Q, whnfFact(tyOf(u))); }
  int e = subFact(u, dom);
  derivation_typing("proj", a, u, Q.v, Q.n); ok = derivation_tyKnown(a, &i1); derivation_tySet(a, a0);
  if (!ok) return false;
  iv_push(P, i1); iv_push(P, e); return true;
}
/* constMems of a structure's constructor, whose fields can be the projections of t */
static IVec ctorMems(Spine sp, int np, Term *t, Term *ts) {
  IVec P = {0}; Term *f = tyOf(sp.h);
  SigmaE *sig = salloc((sp.n ? sp.n : 1) * sizeof(SigmaE)); int j = 0;
  while (j < sp.n && f->kind == K_PI) {
    Term *v = f->u.c.a, *a = sp.args[j], *dom = substMany(sig + (sp.n - j), j, varTy(v));
    if (!(j > np && a->kind == K_PROJ && a->u.pj.e == t && projMemAt(a, j - np, t, ts, dom, &P))) {
      int e = subFact(tyOf(a), dom), y = tyFact(a);
      iv_push(&P, y); iv_push(&P, e);
    }
    sig[sp.n - 1 - j].i = varId(v); sig[sp.n - 1 - j].t = a;
    j++; f = f->u.c.b;
  }
  return P;
}
static bool etaStruct(Term *t, Term *s) {
  size_t m = smark();
  Spine sp = spine(s);
  CDecl *ci = ctorInfo(sp.h);
  bool r = false;
  if (ci) {
    int ctor, nf;
    if (structLike(ci->ind, &ctor, &nf)) {
      int ind = ci->ind, np = ci->np; nf = ci->nf;
      if (sp.n == np + nf) {
        Term *tt = tyOf(t), *ts = tyOf(s);
        r = defeq(tt, ts) || stageVia(tt, ts);
        for (int j = 0; r && j < nf; j++) r = defeq(mkProj(ind, j, t), sp.args[np + j]);
        if (r && derivation_on) {
          IVec P = {0};
          iv_push(&P, derivation_get(tyOf(t), tyOf(s)));
          for (int j = 0; j < nf; j++) iv_push(&P, derivation_get(mkProj(ind, j, t), sp.args[np + j]));
          /* for the model, where t is the tuple of its projections as a member of the structure:
             t's type, its whnf S ps, the memberships of ps and of the constructor's arguments */
          iv_push(&P, tyFact(t)); iv_push(&P, whnfFact(tyOf(t)));
          Spine us = spine(whnf(tyOf(t)));
          IVec sm = constMems(us.h, us.args, us.n), cm = ctorMems(sp, np, t, ts);
          iv_cat(&P, sm); iv_cat(&P, cm);
          int nums[3] = {nf, us.n, sp.n};
          derivation_eq("etaStruct", t, s, P.v, P.n, NULL, 0, nums, 3);
        }
      }
    }
  }
  srelease(m);
  return r;
}
static bool natSucc(Term *t, Term *s) {
  if (t->kind != K_LIT) return false;
  size_t m = smark();
  Spine sp = spine(s);
  bool r = false;
  if (sp.h->kind == K_CONST && sp.h->u.ls->n == 0) {
    if (sp.n == 1) {
      if (sp.h->x == nSucc && mpz_sgn(t->u.n) > 0) {
        mpz_t k; mpz_init(k); mpz_sub_ui(k, t->u.n, 1); Term *l = mkLit(k); mpz_clear(k);
        if (defeq(l, sp.args[0])) {
          if (derivation_on) {
            /* the literal made again, as the SML premise does */
            mpz_t k2; mpz_init(k2); mpz_sub_ui(k2, t->u.n, 1); Term *l2 = mkLit(k2); mpz_clear(k2);
            int p = derivation_get(l2, sp.args[0]); derivation_eq("natSucc", t, s, &p, 1, NULL, 0, NULL, 0);
          }
          r = true;
        }
      }
    } else if (sp.n == 0) r = sp.h->x == nZero && mpz_sgn(t->u.n) == 0 && ok0("natLit", t, s);
  }
  srelease(m);
  return r;
}
static bool unitLike(Term *t, Term *s) {
  Term *ty = whnf(tyOf(t));
  Term *h = headOf(ty);
  if (h->kind != K_CONST) return false;
  int ctor, nf;
  if (!structLike(h->x, &ctor, &nf) || nf != 0) return false;
  if (!defeq(ty, tyOf(s))) return false;
  if (derivation_on) {
    /* for the model, where the structure's type is 1: t's type, its whnf S ps, the memberships of ps */
    size_t m = smark();
    IVec P = {0};
    iv_push(&P, whnfFact(tyOf(t))); iv_push(&P, derivation_get(ty, tyOf(s))); iv_push(&P, tyFact(t)); iv_push(&P, tyFact(s));
    Spine ts = spine(ty);
    IVec sm = constMems(ts.h, ts.args, ts.n);
    iv_cat(&P, sm);
    int nums[1] = {ts.n};
    derivation_eq("unit", t, s, P.v, P.n, NULL, 0, nums, 1);
    srelease(m);
  }
  return true;
}
static bool stuckWhnf(Term *t, Term *s) {
  return appEq(t, s) || stageRecEq(t, s) || stageEta(t, s) || etaExp(t, s) || etaExp(s, t) || etaStruct(t, s) || etaStruct(s, t) ||
         natSucc(t, s) || natSucc(s, t) || unitLike(t, s);
}

/* EXPOUND_WHY: where two terms that should be equal differ: the first argument that does, or the two sides unfolded */
void tc_why(Term *a, Term *b, int d) {
  if (d > 60 || a == b || defeq(a, b)) return;
  char *x = term_str(5, a), *y = term_str(5, b); printf("[why %d] %.600s\n     /= %.600s\n", d, x, y); free(x); free(y);
  Term *a0 = a, *b0 = b; int na = 0, nb = 0;
  for (; a0->kind == K_APP; a0 = a0->u.c.a) na++;
  for (; b0->kind == K_APP; b0 = b0->u.c.a) nb++;
  if (na == nb && na > 0 && a0->kind == b0->kind && (a0->kind == K_CONST ? a0->x == b0->x : defeq(a0, b0))) {
    if (a0 != b0) { x = term_str(3, a0); y = term_str(3, b0); printf("     heads %s / %s\n", x, y); free(x); free(y); }
    Term *p = a, *q = b; Term *fa = NULL, *fb = NULL; int k = 0, i = na;
    for (; p->kind == K_APP; p = p->u.c.a, q = q->u.c.a) { i--; if (!defeq(p->u.c.b, q->u.c.b)) { fa = p->u.c.b; fb = q->u.c.b; k = i; } }
    if (fa) { printf("     argument %d\n", k); tc_why(fa, fb, d + 1); return; }
  }
  if (a->kind == K_LAM && b->kind == K_LAM) { if (!defeq(varTy(a->u.c.a), varTy(b->u.c.a))) tc_why(varTy(a->u.c.a), varTy(b->u.c.a), d + 1); else tc_why(a->u.c.b, inst1(b->u.c.b, b->u.c.a, a->u.c.a), d + 1); return; }
  if (a->kind == K_PI && b->kind == K_PI) { if (!defeq(varTy(a->u.c.a), varTy(b->u.c.a))) tc_why(varTy(a->u.c.a), varTy(b->u.c.a), d + 1); else tc_why(a->u.c.b, inst1(b->u.c.b, b->u.c.a, a->u.c.a), d + 1); return; }
  Term *a1 = whnfCore(a), *b1 = whnfCore(b);
  if (a1 == a && b1 == b) { Term *u = unfold(a), *v = unfold(b); if (u) a1 = u; if (v) b1 = v; if (!u && !v) return; }
  tc_why(a1, b1, d + 1);
}
