/* The environment, whnf, type inference and definitional equality (tc.sml), one to one. */
#include "mlc.h"

static IMap env;              /* name -> CDecl* */
static IMap inspects;         /* def -> inspected parameter (k >= 0) or ~(k+1) */
IMap tc_classes;
static IMap classProjs;
const int abbrevHeight = 1000000000;

/* a worker of a parallel run can have later modules than the one it is at: they are not there for it (state.c) */
CDecl *lookup(int c) {
  uint64_t v; CDecl *d = im_find(&env, (uint64_t)c, &v) ? (CDecl *)(uintptr_t)v : NULL; if (d && d->at > g_modAt) d = NULL;
  if (st_on) { if (d) st_met(d->at); else st_missed(c); }
  return d;
}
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
void addDecl(int c, CDecl *d) {
  d->selfName = c; d->at = g_modAt; st_added(c);
  im_update(&env, (uint64_t)c, (uint64_t)(uintptr_t)d);
  if (d->kind == C_DEF) classifyDef(c, d->value);
}

static int nNat, nZero, nSucc, nTrue, nFalse, nQuotMk, nLog2;
static int nAdd, nSub, nMul, nDiv, nMod, nGcd, nPow, nLand, nLor, nXor, nShl, nShr, nBeq, nBle;
static int nOpBle, nOpBeq, nBleEq, nBeqEq;
static Term *natConst = NULL;
static Term *natTy(void) { if (!natConst) { natConst = mkConst(nNat, ll_empty); promote(natConst); } return natConst; }

/* ---- caches ---- */
static IMap whnfE, whnfCoreE, defeqE, unfoldE, tyTmp, whnfC, whnfCoreC, defeqC, unfoldC, ufE, ufC, localsC;
static KMap instC, instE;
typedef struct { const char *name; uint64_t h, m; } Counter;
static Counter cWhnf = {"whnf"}, cWhnfCore = {"whnf_core"}, cDefeq = {"defeq"}, cInst = {"instantiate"},
               cUnfold = {"unfold (level instance of a value)"}, cTy = {"type slot (infer)"};
/* MLCHECK_UNFOLDS: steps per constant (delta, iota), the most frequent reported at the end */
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
  if (traceAt == -2) { const char *a = getenv("MLCHECK_UNFOLDS_SHOW"); traceAt = a ? atoi(a) : -1; }
  static int only = -2; if (only == -2) { const char *o = getenv("MLCHECK_UNFOLDS_OF"); only = o ? name_intern(o) : -1; }
  if (only >= 0 && c == only) {
    static long stopAt = -2; if (stopAt == -2) { const char *a = getenv("MLCHECK_UNFOLDS_STOP"); stopAt = a ? atol(a) : -1; }
    if (stopAt > 0 && n == (uint64_t)stopAt) { fflush(stdout); __builtin_trap(); }   /* for a debugger's backtrace */
    printf("  [trace] %s #%llu: ", name_str(c), (unsigned long long)n); ppTerm(t, 6); printf("\n");
    if (traceWhy) { printf("    by %s: ", traceWhy); if (traceL) ppTerm(traceL, 7); printf("\n      =?= "); if (traceR) ppTerm(traceR, 7); printf("\n");
      if (traceL && traceR) { printf("      diff: "); ppDiff(traceL, traceR, 200); printf("\n"); } }
  }
  if (traceAt > 0 && n == (uint64_t)traceAt) { printf("  [trace] %s #%llu: ", name_str(c), (unsigned long long)n); ppTerm(t, 14); printf("\n"); }
}
static void traceStep(IMap *m, int c) {
  if (traceOn < 0) { traceOn = getenv("MLCHECK_UNFOLDS") != NULL; if (traceOn) { im_init(&traceDelta, 1024); im_init(&traceIota, 1024); } }
  if (!traceOn) return;
  uint64_t v = 0; if (im_find(m, (uint64_t)c, &v)) im_update(m, (uint64_t)c, v + 1); else im_insert(m, (uint64_t)c, 1);
  traceCount = v + 1;
}
static void traceReport(const char *what, IMap *m) {
  for (int r = 0; r < 25; r++) {
    uint64_t best = 0, bk = 0;
    for (uint32_t i = 0; i < m->cap; i++) if (m->k[i] != ~0ULL && m->v[i] > best) { best = m->v[i]; bk = m->k[i]; }
    if (!best) break;
    printf("  %s %llu %s\n", what, (unsigned long long)best, name_str((int)bk));
    im_update(m, bk, 0);
  }
}
void stats_report(void) {
  if (traceOn > 0) {
    /* the constant of MLCHECK_UNFOLDS_OF first, whether or not among the most frequent */
    const char *o = getenv("MLCHECK_UNFOLDS_OF");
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
static bool tfind(IMap *e, IMap *tm, uint64_t k, Term **r) {
  uint64_t v;
  if (im_find(e, k, &v) || im_find(tm, k, &v)) { *r = (Term *)(uintptr_t)v; return true; }
  return false;
}
static bool envMode(bool keyEnv) { return keyEnv && !cfg.inProof; }
static void tstore(IMap *e, IMap *tm, bool keyEnv, uint64_t k, Term *r) {
  if (envMode(keyEnv)) { promoteEnv(r); im_insert(e, k, (uint64_t)(uintptr_t)r); }
  else im_insert(tm, k, (uint64_t)(uintptr_t)r);
}
void clearCaches(void) {
  im_clear(&whnfC); im_clear(&whnfCoreC); im_clear(&defeqC); im_clear(&unfoldC); km_clear(&instC);
  im_clear(&localsC); im_clear(&ufC); im_clear(&tyTmp);
}
uint64_t cacheEntries(void) {
  return whnfC.cnt + whnfCoreC.cnt + defeqC.cnt + unfoldC.cnt + instC.cnt + tyTmp.cnt + ufC.cnt;
}
bool g_cert_forget = false;
void tc_forget(void) {
  g_cert_forget = true;
  clearEnvCaches(); clearCaches(); im_clear(&ufE);
}
void clearEnvCaches(void) {
  im_clear(&whnfE); im_clear(&whnfCoreE); im_clear(&defeqE); im_clear(&unfoldE); km_clear(&instE);
  im_clear(&ufE); im_clear(&ufC);
  clearEnvGen();
}
void tc_unitEnd(void) {   /* MLCHECK_RL_FORGET, see term.c */
  if (!rl_forget) return;
  clearCaches(); im_clear(&whnfE); im_clear(&whnfCoreE); im_clear(&defeqE); im_clear(&unfoldE); km_clear(&instE); im_clear(&ufE); forgetTyped();
}
uint64_t envEntries(void) { return whnfE.cnt + whnfCoreE.cnt + defeqE.cnt + unfoldE.cnt + instE.cnt + ufE.cnt; }

static uint32_t repE(uint32_t x) { uint64_t p; while (im_find(&ufE, x, &p)) x = (uint32_t)p; return x; }
/* the representative, with path compression in ufC as tc.sml's repAll: on the way back from the
   representative r, a ufC link x -> p whose p now links to r directly is replaced by x -> r, its
   fact by the composite (cert_compress); innermost links first, as the SML recursion does */
static uint32_t *ra_x, *ra_p; static size_t ra_cap;
static uint32_t repAll(uint32_t x) {
  uint64_t p; size_t n = 0;
  for (;;) {
    if (im_find(&ufE, x, &p)) { x = (uint32_t)p; continue; }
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
    if (r != cp && im_find(&ufC, cp, &p) && (uint32_t)p == r) { cert_compress(cx, cp); im_update(&ufC, cx, r); }
  }
  return r;
}
static bool ufParent(uint32_t x, uint32_t *p) {
  uint64_t v;
  if (im_find(&ufE, x, &v) || im_find(&ufC, x, &v)) { *p = (uint32_t)v; return true; }
  return false;
}

void tc_init(void) {
  im_init(&env, 65536); im_init(&inspects, 4096); im_init(&tc_classes, 4096); im_init(&classProjs, 4096);
  IMap *ms[] = {&whnfE, &whnfCoreE, &defeqE, &unfoldE, &tyTmp, &whnfC, &whnfCoreC, &defeqC, &unfoldC, &ufE, &ufC, &localsC};
  for (int i = 0; i < 12; i++) im_init(ms[i], 4096);
  km_init(&instC, 4096); km_init(&instE, 4096);
  nNat = name_intern("Nat"); nZero = name_intern("Nat.zero"); nSucc = name_intern("Nat.succ");
  nTrue = name_intern("Bool.true"); nFalse = name_intern("Bool.false"); nQuotMk = name_intern("Quot.mk");
  nLog2 = name_intern("Nat.log2");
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
  if (km_find(&instE, k1, k2, &rv) || km_find(&instC, k1, k2, &rv)) { cInst.h++; return (Term *)(uintptr_t)rv; }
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
  if (d && d->kind == C_DEF) { *h = d->height; return true; }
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

/* relevelling with a certificate: the type, with unknowns, of a term without them. It is not
   put in the term's slot (the term outlives the unit, the unknowns do not), and without a
   certificate it is inferred again where needed; with one, every typing fact asks for the types
   of the subterms, which made the facts of a deep term exponential in its depth. Kept here for
   the unit (clearPadTy) */
static IMap padTy; static bool padTyInit = false;
void clearPadTy(void) { if (padTyInit) im_clear(&padTy); }
static Term *knownTy(Term *t) {
  if (t->ty) return t->ty;
  uint64_t v;
  if (padTyInit && padTy.cnt && im_find(&padTy, t->id, &v)) return (Term *)(uintptr_t)v;
  if (isEnv(t) && im_find(&tyTmp, t->id, &v)) return (Term *)(uintptr_t)v;
  return NULL;
}
static void placeTy(Term *r, Term *u) {
  if (u->pad && !r->pad) {   /* a type with unknowns for a term without */
    if (cert_on) { if (!padTyInit) { im_init(&padTy, 4096); padTyInit = true; } im_update(&padTy, r->id, (uint64_t)(uintptr_t)u); }
    return;
  }
  if (!isEnv(r)) r->ty = u;
  else if (cfg.inProof && u->gen < r->gen) im_insert(&tyTmp, r->id, (uint64_t)(uintptr_t)u);
  else { promoteEnv(u); r->ty = u; noteTyped(r); }
}
static void tyCert(Term *t, Term *u);
/* r was reached from t by reduction: a known type of t is passed on */
static void inheritTy(Term *t, Term *r) {
  if (t == r || !cfg.inheritTypes) return;
  if (knownTy(r)) return;
  Term *u = knownTy(t);
  if (!u) return;
  /* relevelling: a type's own type can be a larger sort than its structure gives (the instance of a
     variable's type at a smaller one): r's sort is inferred, the least (as mlcheck does) */
  if (rl_on) {
    Term *q = u; while (q->kind == K_PI) q = q->u.c.b;
    if (q->kind == K_SORT && !lv_isZeroL(q->u.l)) return;
  }
  /* with a certificate, not when the reduction dropped a free variable of t: t's typing would
     rest on that variable's assumption, out of its scope where r is used; r's type is
     inferred instead */
  if (cert_on && !fvs_subset(cert_vars(t), cert_vars(r))) return;
  if (cert_on) {
    int p[2], i;
    /* t's type can be known without its fact: from an earlier module or unit whose facts are gone */
    if (!cert_tyKnown(t, &i)) { tyCert(t, u); if (!cert_tyKnown(t, &i)) i = cert_miss("type", t, u); }
    p[0] = i;
    p[1] = cert_get(t, r);
    cert_typing("conv", r, u, p, 2);
    /* a proof reached by reduction is marked, as tyCert marks one */
    if ((r->kind == K_APP || r->kind == K_LAM || r->kind == K_LET || r->kind == K_PROJ) && isProp(u))
      cert_markProof(r);
  }
  placeTy(r, u);
}

static IVec betaMems(Term *f, Term **args, int n);

static Term *unfold(Term *t) {
  size_t m = smark();
  Spine s = spine(t);
  Term *v = valueOf(s.h);
  Term *r = NULL;
  if (v) {
    traceStep(&traceDelta, s.h->x); if (traceOn > 0) traceTerm(s.h->x, traceCount, t);
    r = beta(v, s.args, s.n);
    if (cert_on) { IVec p = betaMems(v, s.args, s.n); cert_eq("delta", t, r, p.v, p.n, NULL, 0, NULL, 0); }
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
  if (cert_on && r != e) {
    size_t m = smark();
    Spine s = spine(e);
    IVec p = betaMems(s.h, s.args, s.n);
    cert_eq("beta", e, r, p.v, p.n, NULL, 0, NULL, 0);
    srelease(m);
  }
  return r;
}

/* ---------------- the type slot ---------------- */
static int eagerTy(void) { static int e = -1; if (e < 0) e = getenv("MLCHECK_LAZY_TY") ? 0 : 1; return e; }
static Term *infer(Term *t);

Term *tyOf(Term *t) {
  /* MLCHECK_CERT_FORGET: a type kept from an earlier module has no typing fact now; it is
     inferred again, so that the type and the fact made with it are the same term */
  if (t->ty) { int i; if (!g_cert_forget || !cert_on || cert_tyKnown(t, &i)) { cTy.h++; return t->ty; } t->ty = NULL; }
  uint64_t v;
  if (isEnv(t) && im_find(&tyTmp, t->id, &v)) { cTy.h++; return (Term *)(uintptr_t)v; }
  if (padTyInit && padTy.cnt && im_find(&padTy, t->id, &v)) { cTy.h++; return (Term *)(uintptr_t)v; }
  cTy.m++;
  Term *u = infer(t);
  placeTy(t, u);
  return u;
}
Term *constType(int c, LevelList *ls) {
  CDecl *d = declOf(c); rl_site = c;
  size_t m = smark();
  LSubst *s = levelSubst(d->lps, d->nlps, ls);
  Term *r = instLevels(s, d->nlps, d->ty);
  srelease(m);
  return r;
}
Level *sortOf(Term *t) {
  Term *w = whnf(t);
  if (w->kind == K_SORT) return w->u.l;
  char *s = term_str(4, t); Str b; str_init(&b); str_add(&b, "not a type: "); str_add(&b, s); free(s);
  char msg[4096]; snprintf(msg, sizeof msg, "%s", b.s); str_free(&b);
  err(msg);
}
/* an inferred type against an expected one. Relevelling: sorts are cumulative and the codomain of a
   function type is covariant, the constraint on the heights is logged; otherwise defeq. */
bool rl_alt = false, rl_mono = false;   /* rl_mono: structures as subsets of themselves at a higher stage (monoSub) */
static int monoSub(Term *wi, Term *we);
static bool outParamT(Term *t) {
  static int nm = -1; if (nm < 0) nm = name_intern("outParam");
  return t->kind == K_APP && t->u.c.a->kind == K_CONST && t->u.c.a->x == nm;
}
bool subtypeT(Term *inf, Term *exp) {
  if (!rl_on) return defeq(exp, inf);
  if (inf == exp) return true;
  Term *wi = whnfCore(inf), *we = whnfCore(exp);
  if (wi->kind == K_SORT && we->kind == K_SORT) {
    Level *a = wi->u.l, *b = we->u.l;
    if (a == b) return true;
    if (!lv_eq_quiet(a, b)) return false;
    if (lv_hgt(a) != lv_hgt(b)) rl_log(1, lv_hgt(a), lv_hgt(b));
    return true;
  }
  { int q = monoSub(wi, we); if (q >= 0) return q; }
  if (wi->kind == K_PI && we->kind == K_PI) {
    if (!defeq(varTy(we->u.c.a), varTy(wi->u.c.a))) return false;
    Term *be = we->u.c.a == wi->u.c.a ? we->u.c.b : inst1(we->u.c.b, we->u.c.a, wi->u.c.a);
    return subtypeT(wi->u.c.b, be);
  }
  /* a definition of a sort or function type on one side, or outParam on both: its value, since an equation would ask
     for equal heights */
  if (wi->kind == K_SORT || we->kind == K_SORT || wi->kind == K_PI || we->kind == K_PI || (outParamT(wi) && outParamT(we))) {
    Term *ui = whnf(inf), *ue = whnf(exp);
    if ((ui != wi || ue != we) && ui->kind == ue->kind && (ui->kind == K_SORT || ui->kind == K_PI)) return subtypeT(ui, ue);
  }
  return defeq(exp, inf);
}
static void tyCert(Term *t, Term *u);
int tyFact(Term *x) {
  Term *u = tyOf(x);
  int i;
  if (cert_tyKnown(x, &i)) return i;
  /* the type is known from an earlier module, whose facts are gone */
  if (g_cert_forget || !eagerTy()) { tyCert(x, u); if (cert_tyKnown(x, &i)) return i; }
  return cert_miss("type", x, x);
}
static int whnfFact(Term *x) { Term *w = whnf(x); return cert_get(x, w); }
static int eqFact(Term *a, Term *b) {
  int i;
  if (cert_find(a, b, &i)) return i;
  defeq(a, b);
  return cert_get(a, b);
}
/* relevelling, where subtypeT(inf, exp) holds: inf == exp if that is a fact or the two are
   convertible without new constraints on heights; otherwise inf is a subset of exp, along
   subtypeT: sorts by their heights (subSort), function types with convertible domains by their
   codomains (subPi, its variable inf's), each side through its weak head normal form (sub) */
int subFact(Term *inf, Term *exp) {
  static int nosub = -1; if (nosub < 0) nosub = getenv("MLCHECK_RL_NOSUB") ? 1 : 0;
  if (nosub) return eqFact(exp, inf);
  int i;
  if (cert_find(exp, inf, &i)) return i;
  { extern bool cert_findSub(Term *, Term *, int *); if (cert_findSub(inf, exp, &i)) return i; }
  Term *wi = whnfCore(inf), *we = whnfCore(exp);
  int core = 0;
  if (wi->kind == K_SORT && we->kind == K_SORT) {
    if (wi == we) return eqFact(exp, inf);
    core = cert_sub("subSort", wi, we, NULL, 0, NULL, 0);
  } else if (wi->kind == K_PI && we->kind == K_PI && wi != we) {
    int p[2];
    p[0] = eqFact(varTy(we->u.c.a), varTy(wi->u.c.a));
    /* the variable both bodies are opened with: inf's, unless its number is free in exp (then it
       would stand for two variables in the fact): a fresh one, as binderEq */
    Term *x, *bi, *be;
    if (we->u.c.a == wi->u.c.a && !fvs_member(varId(wi->u.c.a), wi->fvs)) { x = wi->u.c.a; bi = wi->u.c.b; be = we->u.c.b; }
    else if (!fvs_member(varId(wi->u.c.a), we->fvs) && !fvs_member(varId(wi->u.c.a), wi->fvs)) { x = wi->u.c.a; bi = wi->u.c.b; be = inst1(we->u.c.b, we->u.c.a, x); }
    else { x = mkVar(freshId(), varTy(wi->u.c.a), NULL); bi = inst1(wi->u.c.b, wi->u.c.a, x); be = inst1(we->u.c.b, we->u.c.a, x); }
    p[1] = subFact(bi, be);
    core = cert_sub("subPi", wi, we, p, 2, &x, 1);
  } else return eqFact(exp, inf);
  int q[3]; q[0] = cert_get(inf, wi); q[1] = core; q[2] = cert_get(exp, we);
  return cert_sub("sub", inf, exp, q, 3, NULL, 0);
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
    int e = rl_on ? subFact(ta, dom) : eqFact(dom, ta);
    int y = tyFact(a);
    iv_push(&acc, y); iv_push(&acc, e);
    sig[n - 1 - j].i = varId(v); sig[n - 1 - j].t = a;
    j++; f = f->u.c.b;
  }
  return acc;
}
static IVec constMems(Term *c, Term **args, int n) { return betaMems(tyOf(c), args, n); }
static void iv_cat(IVec *a, IVec b) { for (int k = 0; k < b.n; k++) iv_push(a, b.v[k]); }

static Term *projTypeF(int s, int i, Term *e, IVec *steps);
Term *projType(int s, int i, Term *e) { return projTypeF(s, i, e, NULL); }

/* Stage model: the sort of an instance S ps of a structure whose declared level is above a field's
   because later fields depend on it (CDecl.bump: a dependent pair). If in this instance no field's type,
   after head reduction, mentions an earlier field that is not a proposition (the family is constant), the
   instance is in the stage of its fields: the maximum of their sorts. NULL: the declared sort stays.
   MLCHECK_RL_NOINST: off. */
static Term *instSort(Term *t, Term *declared) {
  static int off = -1; if (off < 0) off = getenv("MLCHECK_RL_NOINST") ? 1 : 0;
  if (off) return NULL;
  Term *h = t; int n = 0;
  while (h->kind == K_APP) { h = h->u.c.a; n++; }
  if (h->kind != K_CONST) return NULL;
  CDecl *d = lookup(h->x);
  if (!d || d->kind != C_IND || !d->bump || d->nctors != 1 || d->isRec || d->ni != 0 || n != d->np) return NULL;
  if (lv_isZeroL(declared->u.l)) return NULL;
  size_t m = smark();
  Spine s = spine(t);
  Term *ct = constType(d->ctors[0], h->u.ls);
  for (int k = 0; k < d->np; k++) {
    Term *w = whnf(ct);
    if (w->kind != K_PI) { srelease(m); return NULL; }
    ct = inst1(w->u.c.b, w->u.c.a, s.args[k]);
  }
  Term *fields[64]; int nfl = 0;
  Level *hgt = lv_succ(lv_zero);
  bool ok = true;
  for (;;) {
    Term *w = whnf(ct);
    if (w->kind != K_PI) break;
    Term *v = w->u.c.a;
    Term *ft = whnfCore(varTy(v));
    Level *u = sortOf(tyOf(varTy(v)));
    for (int q = 0; q < nfl && ok; q++)
      if (!lv_isZeroL(u) && fvs_member(varId(fields[q]), ft->fvs) && !lv_isZeroL(sortOf(tyOf(varTy(fields[q]))))) ok = false;
    if (!ok || nfl == 64) { ok = false; break; }
    fields[nfl++] = v;
    if (!lv_isZeroL(u)) hgt = lv_mk(L_MAX, hgt, lv_hgt(u), 0);
    ct = w->u.c.b;
  }
  srelease(m);
  if (!ok) return NULL;
  return mkSort(lv_dual(lv_lean(declared->u.l), hgt));
}
/* v occurs in t outside proofs (a proof is 0 in the model): what makes a function type dependent in the stage rule */
static bool occIn(IMap *seen, int32_t x, Term *t) {
  if (!fvs_member(x, t->fvs)) return false;
  if (t->kind == K_VAR) return true;
  if (im_find(seen, t->id, NULL)) return false;
  im_insert(seen, t->id, 1);
  if ((t->kind == K_APP || t->kind == K_LAM || t->kind == K_PROJ || t->kind == K_LET) && isProof(t)) return false;
  switch (t->kind) {
    case K_APP: return occIn(seen, x, t->u.c.a) || occIn(seen, x, t->u.c.b);
    case K_PROJ: return occIn(seen, x, t->u.pj.e);
    case K_LAM: case K_PI: case K_LET: {
      Term *w = t->u.c.a;
      return occIn(seen, x, varTy(w)) || (varValOpt(w) && occIn(seen, x, varValOpt(w))) || occIn(seen, x, t->u.c.b);
    }
    default: return true;
  }
}
bool tc_occurs(Term *v, Term *t) {
  if (!fvs_member(varId(v), t->fvs)) return false;
  static int old = -1; if (old < 0) old = getenv("MLCHECK_RL_OCCPROOF") ? 1 : 0;
  if (old) return true;
  if (isProof(v)) return false;
  IMap seen; im_init(&seen, 16); bool r = occIn(&seen, varId(v), t); im_free(&seen); return r;
}
static Term *infer0(Term *t) {
  switch (t->kind) {
    case K_SORT: return mkSort(lv_succ(t->u.l));
    case K_CONST: return constType(t->x, t->u.ls);
    case K_VAR: return varTy(t);
    case K_APP: {
      Term *w = whnf(tyOf(t->u.c.a));
      if (w->kind == K_PI) {
        Term *r = inst1(w->u.c.b, w->u.c.a, t->u.c.b);
        if (rl_on && r->kind == K_SORT && rl_stages()) { Term *q = instSort(t, r); if (q) return q; }
        return r;
      }
      err("application of a non-function");
    }
    case K_LAM: {
      Term *tb = tyOf(t->u.c.b);
      return mkPi(t->u.c.a, cfg.cheapBeta ? cheapBetaReduce(tb) : tb);
    }
    case K_PI: {
      Level *a = sortOf(tyOf(varTy(t->u.c.a)));
      Level *b = sortOf(tyOf(t->u.c.b));
      return mkSort(lv_pi2(a, b, rl_on && !lv_isZeroL(b) ? tc_occurs(t->u.c.a, t->u.c.b) : fvs_member(varId(t->u.c.a), t->u.c.b->fvs)));
    }
    case K_LET: return inst1(tyOf(t->u.c.b), t->u.c.a, varVal(t->u.c.a));
    case K_LIT: return natTy();
    case K_PROJ: return projType(t->u.pj.s, t->x, t->u.pj.e);
  }
  return NULL;
}
static void tyCert(Term *t, Term *u) {
  size_t m = smark();
  IVec P = {0};
  const char *rule = NULL;
  switch (t->kind) {
    case K_SORT: rule = "sort"; break;
    case K_CONST: rule = "const"; break;
    case K_LIT: rule = "lit"; break;
    case K_VAR:
      rule = "var";
      if (t->u.c.b) { Term *x = t->u.c.b; iv_push(&P, tyFact(x)); iv_push(&P, rl_on ? subFact(tyOf(x), varTy(t)) : eqFact(tyOf(x), varTy(t))); }
      break;
    case K_APP: {
      Term *f = t->u.c.a, *a = t->u.c.b;
      Term *tf = tyOf(f), *w = whnf(tf);
      rule = "app";
      iv_push(&P, tyFact(f)); iv_push(&P, cert_get(tf, w));
      if (w->kind == K_PI) { iv_push(&P, tyFact(a)); Term *ta = tyOf(a); iv_push(&P, rl_on ? subFact(ta, varTy(w->u.c.a)) : eqFact(varTy(w->u.c.a), ta)); }
      break;
    }
    case K_LAM: {
      Term *tb = tyOf(t->u.c.b);
      Term *cb = cfg.cheapBeta ? cheapBetaReduce(tb) : tb;
      rule = "lam";
      iv_push(&P, tyFact(t->u.c.b)); iv_push(&P, cert_get(tb, cb));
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
     certificate marks it, and its typing carries the type's typing and sort, which the model's
     reading of a proof as 0 needs */
  if ((t->kind == K_APP || t->kind == K_LAM || t->kind == K_LET || t->kind == K_PROJ) && isProp(u)) {
    iv_push(&P, tyFact(u)); iv_push(&P, whnfFact(tyOf(u)));
    cert_markProof(t);
  }
  cert_typing(rule, t, u, P.v, P.n);
  srelease(m);
}
/* MLCHECK_LAZY_TY (Shade's, main tree): the typing fact of an inferred type is made only when
   tyFact asks for it; made at every inference, nearly all were never written (99.7% in
   Mathlib.LinearAlgebra.TensorProduct.Tower). A proof is still marked here, as tyCert marks one */
static Term *infer(Term *t) {
  Term *u = infer0(t);
  if (cert_on) {
    if (eagerTy()) tyCert(t, u);
    else if ((t->kind == K_APP || t->kind == K_LAM || t->kind == K_LET || t->kind == K_PROJ) && isProp(u))
      cert_markProof(t);
  }
  return u;
}

/* the type of field i of e, a structure s; with the whnf facts of the walk (certificates) */
static Term *projTypeF(int s, int i, Term *e, IVec *steps) {
  size_t m = smark();
  Term *ety = whnf(tyOf(e));
  Spine sp = spine(ety);
  if (sp.h->kind != K_CONST) err("projection of a non-structure");
  int I = sp.h->x; LevelList *ls = sp.h->u.ls;
  if (mono_base(I) != s) err("projection: wrong structure");
  CDecl *di = lookup(I);
  if (di && di->kind == C_IND && di->nctors == 1 && !lookup(di->ctors[0])) raise_unknown(di->ctors[0]);
  int ctor, nf;
  CDecl *sd = structLike(I, &ctor, &nf);
  if (!sd) err("projection of a non-structure-like type");
  if (!(i < nf && sp.n == sd->np)) err("projection: bad index or parameters");
  Term **notes = NULL; int nn = 0, cn = 0;
  Term *t = constType(ctor, ls);
  int k = 0, ai = 0;
  Term *r;
  for (;;) {
    if (cert_on) {
      if (nn == cn) { cn = cn ? 2 * cn : 16; Term **x = salloc(cn * sizeof(Term *)); if (nn) memcpy(x, notes, nn * sizeof(Term *)); notes = x; }
      notes[nn++] = t;
    }
    Term *w = whnf(t);
    if (w->kind != K_PI) err("projection: constructor type");
    Term *v = w->u.c.a, *b = w->u.c.b;
    if (ai < sp.n) { t = inst1(b, v, sp.args[ai]); ai++; }
    else if (k == i) { r = varTy(v); break; }
    else { t = inst1(b, v, mkProj(s, k, e)); k++; }
  }
  if (cert_on) {
    /* the whnf facts of the walk (made in certificate mode even when not asked for, as in SML) */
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
void cert_typeOf(Term *t) {
  Handler h;
  if (TRY(h)) { tyOf(t); try_pop(&h); }
}
/* t is a proof: its type is a proposition (isProp(t) says that t is one) */
bool isProof(Term *t) {
  Handler h; volatile bool r = false;
  if (TRY(h)) { Term *u = tyOf(t); try_pop(&h); r = isProp(u); }
  else { if (g_ex != EX_TYPE) rethrow(); r = false; }
  return r;
}
bool isProp(Term *t) {
  Handler h; volatile bool r = false;
  if (TRY(h)) { r = lv_isZeroL(sortOf(tyOf(t))); try_pop(&h); }
  else { if (g_ex != EX_TYPE) rethrow(); r = false; }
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
typedef struct { Term **v; int n, cap; } TVec;
static void tv_push(TVec *v, Term *x) {
  if (v->n == v->cap) { int nc = v->cap ? 2 * v->cap : 16; Term **nv = salloc(nc * sizeof(Term *)); if (v->n) memcpy(nv, v->v, v->n * sizeof(Term *)); v->v = nv; v->cap = nc; }
  v->v[v->n++] = x;
}
Term *whnfCore(Term *t) {
  if (whnfCoreFinal(t)) return t;
  Term *r;
  if (tfind(&whnfCoreE, &whnfCoreC, t->id, &r)) { cWhnfCore.h++; return r; }
  cWhnfCore.m++;
  size_t m = smark();
  TVec trail = {0};
  if (cert_on) tv_push(&trail, t);
  Term *u = t;
  for (;;) {
    if (whnfCoreFinal(u)) { r = u; break; }
    Term *c;
    if (u != t && tfind(&whnfCoreE, &whnfCoreC, u->id, &c)) { inheritTy(u, c); r = c; if (cert_on) tv_push(&trail, c); break; }
    Term *u2 = whnfStep(u);
    if (!u2) { r = u; break; }
    inheritTy(u, u2);
    if (cert_on) tv_push(&trail, u2);
    u = u2;
  }
  if (cert_on) cert_chain(trail.v, trail.n);
  srelease(m);
  tstore(&whnfCoreE, &whnfCoreC, isEnv(t), t->id, r);
  return r;
}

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
  Term *w = whnf(e);
  Term *r = projOfCtor(i, w);
  if (r && cert_on) {
    size_t m = smark();
    IVec P = {0};
    iv_push(&P, cert_get(e, w));
    Spine s = spine(w);
    iv_cat(&P, constMems(s.h, s.args, s.n));
    cert_eq("proj", t, r, P.v, P.n, NULL, 0, NULL, 0);
    srelease(m);
  }
  return r;
}
static Term *quotRed(Term *f, Term **args, int n, int qi, int fi) {
  if (n <= qi) return NULL;
  Term *m0 = whnf(args[qi]);
  size_t mk_ = smark();
  Spine s = spine(m0);
  Term *r = NULL;
  /* for the certificate, Quot.mk's type and relation are the eliminator's up to conversion: the
     model's quotient takes its relation through a choice, so the equations are part of the fact */
  if (s.h->kind == K_CONST && mono_base(s.h->x) == nQuotMk && s.n == 3 &&
      (!cert_on || qi < 2 || (defeq(args[0], s.args[0]) && defeq(args[1], s.args[1])))) {
    r = mkApps(mkApp(args[fi], s.args[2]), args + qi + 1, n - qi - 1);
    if (cert_on) {
      /* the major's chain, the memberships of the arguments up to the function's, then of
         Quot.mk's, then the equations of its type and relation to the eliminator's: the model's
         lemma (quotlift_iota) takes them */
      IVec P = {0};
      iv_push(&P, cert_get(args[qi], m0));
      iv_cat(&P, constMems(f, args, qi));
      iv_cat(&P, constMems(s.h, s.args, s.n));
      if (qi >= 2) { iv_push(&P, cert_get(args[0], s.args[0])); iv_push(&P, cert_get(args[1], s.args[1])); }
      cert_eq("quot", mkApps(f, args, n), r, P.v, P.n, NULL, 0, NULL, 0);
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
        if (cert_on) {
          IVec P = {0};
          int l[2]; l[0] = cert_get(tyOf(major), ty); l[1] = cert_get(ty, tyOf(mm));
          iv_push(&P, cert_trans(l, 2)); iv_push(&P, tyFact(major)); iv_push(&P, tyFact(mm));
          iv_push(&P, tyFact(tyOf(major))); iv_push(&P, whnfFact(tyOf(tyOf(major))));
          cert_eq("pirr", major, mm, P.v, P.n, NULL, 0, NULL, 0);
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
      for (int j = 0; j < nf; j++) as[s.n + j] = mkProj(mono_base(I), j, major);
      Term *mm = mkApps(mkConst(ctor, s.h->u.ls), as, s.n + nf);
      if (cert_on) { int p[2]; p[0] = tyFact(major); p[1] = whnfFact(tyOf(major)); cert_eq("etaCtor", major, mm, p, 2, NULL, 0, NULL, 0); }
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
  if (cert_on) cert_eq("natLit", major2, major3, NULL, 0, NULL, 0, NULL, 0);
  Term *major = rec->recInd >= 0 ? (isCtorApp(major3) ? major3 : toCtorWhenStruct(rec->recInd, major3)) : major3;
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
      if (cert_on) {
        Term *t = mkApps(f, args, n);
        IVec P = {0};
        Term *ch[5] = {major0, major1, major2, major3, major};
        iv_push(&P, cert_chain(ch, 5));
        iv_push(&P, tyFact(t));
        iv_cat(&P, constMems(f, args, majorIdx + 1));   /* the major's too: Eq.rec's value takes it */
        iv_cat(&P, constMems(ms.h, ms.args, ms.n));
        int nums[2] = {rule->nf, majorIdx};
        cert_eq("iota", t, r, P.v, P.n, NULL, 0, nums, 2);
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
   or a field among the bs; the instantiated left side must be the term itself (certificate:
   "eqn", from the theorem's membership). */
typedef struct EqRule {
  int thm, ctor;      /* the theorem, the constructor */
  int na, nb, nx;     /* the arguments of R before the major, the major's arguments, the binders */
  int *src;           /* per binder: i (as) or -(j+1) (bs) */
  int at;             /* the number of its module (state.c) */
  struct EqRule *next;
} EqRule;
static IMap eqRules;              /* R -> EqRule list */
static bool eqRulesInit = false;
long eqRuleSteps = 0, eqRuleMisses = 0;

/* a worker of a parallel run that goes on with an earlier module: the rules of the later ones it has are not there yet
   (ruleAt), and what the caches hold may rest on them */
static int *ruleAts = NULL; static int nruleAts = 0, capRuleAts = 0, ruleUsed = 0;
static void ruleNote(int at) {
  if (at > ruleUsed && at == g_modAt && st_on) ruleUsed = at;
  if (nruleAts && ruleAts[nruleAts - 1] == at) return;
  if (nruleAts == capRuleAts) { capRuleAts = capRuleAts ? 2 * capRuleAts : 64; ruleAts = xrealloc(ruleAts, capRuleAts * sizeof(int)); }
  ruleAts[nruleAts++] = at;
}
void tc_rulesAt(int at) {
  if (ruleUsed > at) { clearEnvCaches(); clearTemp(); clearCaches(); cfg.envClears++; ruleUsed = 0; }
  for (int k = 0; k < nruleAts; k++) if (ruleAts[k] <= at && ruleAts[k] > ruleUsed) ruleUsed = ruleAts[k];
}
void tc_addEqRule(int thm) {
  if (!eqRulesInit) { im_init(&eqRules, 256); eqRulesInit = true; }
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
    /* relevelling: the level is Lean's parameter with a height; the rule is for the parameter
       as its own height only (an instance of the theorem is then the term's own levels) */
    for (int k = 0; !why && k < ls->n; k++) {
      Level *q = lv_lean(ls->l[k]);
      if (q->kind != L_PARAM || q->p != d->lps[k]) why = "levels";
      else if (!lv_eq_quiet(lv_hgt(ls->l[k]), q)) { why = "heights"; if (getenv("MLCHECK_RL_SHOW")) { Str sb; str_init(&sb); lv_toString(&sb, ls->l[k]); printf("    rule level %d: %s\n", k, sb.s); } }
    }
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
  r->thm = thm; r->ctor = c.h->x; r->na = l.n - 1; r->nb = c.n; r->nx = nx; r->src = src; r->at = g_modAt; st_ruled(thm); ruleNote(g_modAt);
  uint64_t v; r->next = im_find(&eqRules, (uint64_t)l.h->x, &v) ? (EqRule *)(uintptr_t)v : NULL;
  im_update(&eqRules, (uint64_t)l.h->x, (uint64_t)(uintptr_t)r);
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
  for (EqRule *r = rs; r; r = r->next) if (r->ctor == h->x && r->at <= g_modAt) { if (st_on) st_met(r->at); return r; }
  return NULL;
}
/* t reduced until a constructor of the rules shows (whnfCore, then unfolding), or NULL; *fact:
   t == that, in the certificate */
static Term *reduceNat(Term *t);
static Term *toRuleCtor(Term *t, EqRule *rs, int *fact) {
  size_t m = smark();
  TVec trail = {0};
  if (cert_on) tv_push(&trail, t);
  Term *u = t, *r = NULL;
  for (;;) {
    Term *c = whnfCore(u);
    inheritTy(u, c);
    if (cert_on) tv_push(&trail, c);
    if (ruleAt(rs, c)) { r = c; break; }
    /* as whnf: operations on literals computed first, never unfolded (Nat.beq of large numbers) */
    Term *x = reduceNat(c);
    if (traceOn > 0) { traceL = t; traceR = NULL; traceWhy = "toRuleCtor"; }
    if (x) inheritTy(c, x); else x = unfold(c);
    if (!x) break;
    if (cert_on) tv_push(&trail, x);
    u = x;
  }
  if (r && cert_on) *fact = cert_chain(trail.v, trail.n);
  srelease(m);
  return r;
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
    /* relevelling: the theorem's constructor has the heights the recursor's levels give it, the
       term's its own: the same up to heights (constraints, or cumulative places), and the major
       is rewritten to the theorem's */
    if (rl_on && T && e.n == 3 && e.args[1] != lhs) {
      Spine le = spine(e.args[1]);
      bool same = le.h == f && le.n == na + 1;
      for (int j = 0; same && j < na; j++) same = le.args[j] == args[j];
      if (same && defeq(major, le.args[na])) {
        if (cert_on) { int l[2]; l[0] = chain; l[1] = cert_get(major, le.args[na]); chain = cert_trans(l, 2); }
        lhs = e.args[1];
      }
    }
    if (T && e.n == 3 && e.args[1] == lhs) {
      res = mkApps(e.args[2], args + na + 1, n - na - 1);
      eqRuleSteps++;
      if (cert_on) {
        Term *t = mkApps(f, args, n);
        IVec P = {0};
        iv_push(&P, chain);
        iv_push(&P, tyFact(thmC));
        iv_cat(&P, constMems(thmC, vals, rule->nx));
        int nums[2] = {na, rule->nx};
        cert_eq("eqn", t, res, P.v, P.n, &thmC, 1, nums, 2);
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
      if (t->u.c.b) { if (cert_on) cert_eq("zeta", t, t->u.c.b, NULL, 0, NULL, 0, NULL, 0); return t->u.c.b; }
      return NULL;
    case K_LET: {
      Term *r = inst1(t->u.c.b, t->u.c.a, varVal(t->u.c.a));
      if (cert_on) cert_eq("zeta", t, r, NULL, 0, NULL, 0, NULL, 0);
      return r;
    }
    case K_PROJ: return reduceProj(t, t->x, t->u.pj.e);
    case K_APP: {
      size_t m = smark();
      Spine s = spine(t);
      Term *f0 = s.h, *f = whnfCore(f0), *r;
      if (f->kind == K_LAM) {
        r = beta(f, s.args, s.n);
        if (cert_on) {
          Term *t2 = mkApps(f, s.args, s.n);
          int p = cert_get(f0, f), nums = s.n;
          cert_eq("congFun", t, t2, &p, 1, NULL, 0, &nums, 1);
          IVec bm = betaMems(f, s.args, s.n);
          cert_eq("beta", t2, r, bm.v, bm.n, NULL, 0, NULL, 0);
          Term *ch[3] = {t, t2, r};
          cert_chain(ch, 3);
        }
      } else if (f == f0) r = reduceRec(f, s.args, s.n);
      else {
        r = mkApps(f, s.args, s.n);
        if (cert_on) { int p = cert_get(f0, f), nums = s.n; cert_eq("congFun", t, r, &p, 1, NULL, 0, &nums, 1); }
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
/* in certificate mode, an operation is computed on literals only once the theorems of
   ImplAux.NatOp that determine it (and the operations it is made of) are checked: the
   certificate's fact is proved from them (Sem_Cert natop_*); the others go by definitions */
static bool natOpReady(int c) {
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
  const char **ts = c == nSucc ? (const char *[]){NULL} : c == nAdd ? add : c == nMul ? mul : c == nSub ? sub :
                    c == nPow ? pow : c == nOpBle ? ble : c == nOpBeq ? beq : c == nDiv || c == nMod ? divmod :
                    c == nLand ? land : c == nLor ? lor : c == nXor ? xor : c == nShl ? shl : c == nShr ? shr :
                    c == nGcd ? gcd : NULL;
  if (!ts) return false;
  for (; *ts; ts++) {
    char b[128]; snprintf(b, sizeof b, "ImplAux.NatOp.%s", *ts);
    if (!lookup(name_intern(b))) return false;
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
  if (cert_on) {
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
      else if (c == nLog2) { if (natValue(s.args[0], x)) { mpz_set_ui(z, mpz_sgn(x) <= 0 ? 0 : log2z(x)); r = mkLit(z); } }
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
/* in certificate mode: small arithmetic of structural definitions goes by the definitions */
static bool certUnfoldsNat(Term *t) {
  size_t m = smark();
  Spine s = spine(t);
  bool r = false;
  if (s.h->kind == K_CONST && s.h->u.ls->n == 0) {
    int c = s.h->x;
    /* closed first: natValue's whnf of an open argument (x + 32768) computes it by definitions */
    if ((c == nAdd || c == nSub || c == nMul || c == nPow || c == nBeq || c == nBle) && s.n == 2 && natArgsClosed(t)) {
      mpz_t x; mpz_init(x);
      bool small = true;
      for (int j = 0; j < 2 && small; j++) small = natValue(s.args[j], x) && mpz_cmp_si(x, cfg.certNatUnfold) <= 0;
      mpz_clear(x);
      if (small) {
        Term *q = reduceNat0(t);
        if (q) r = q->kind == K_LIT ? mpz_cmp_si(q->u.n, cfg.certNatUnfold) <= 0 : true;
      }
    }
  }
  srelease(m);
  return r;
}
/* in certificate mode: Nat.ble a b = toBool (ImplAux.NatOp.ble a b) on literals, by the theorem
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
    if (lits && lookup(thm) && natOpReady(s.h->x == nBle ? nOpBle : nOpBeq)) {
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
        cert_eq("thmEq", t, r, P.v, P.n, &thmC, 1, nums, 1);
      }
    }
  }
  srelease(m);
  return r;
}
static Term *reduceNat(Term *t) {
  if (cert_on && cfg.certNatUnfold > 0 && certUnfoldsNat(t)) return NULL;
  if (cert_on) { Term *q = boolOpByEq(t); if (q) return q; }
  Term *r = reduceNat0(t);
  if (r && cert_on) {
    size_t m = smark();
    Spine s = spine(t);
    int *p = salloc((s.n ? s.n : 1) * sizeof(int));
    for (int j = 0; j < s.n; j++) p[j] = whnfFact(s.args[j]);
    cert_eq("nat", t, r, p, s.n, NULL, 0, NULL, 0);
    srelease(m);
  }
  return r;
}

Term *whnf(Term *t) {
  switch (t->kind) {
    case K_SORT: case K_PI: case K_LAM: case K_LIT: return t;
    case K_VAR: if (!t->u.c.b) return t; break;
    default: break;
  }
  Term *r;
  if (tfind(&whnfE, &whnfC, t->id, &r)) { cWhnf.h++; return r; }
  cWhnf.m++;
  size_t m = smark();
  TVec trail = {0};
  if (cert_on) tv_push(&trail, t);
  Term *u = t;
  for (;;) {
    Term *t1 = whnfCore(u);
    inheritTy(u, t1);
    Term *x = reduceNat(t1);
    if (x) { inheritTy(t1, x); if (cert_on) { tv_push(&trail, t1); tv_push(&trail, x); } u = x; continue; }
    if (traceOn > 0) { traceL = t; traceR = NULL; traceWhy = "whnf"; }
    x = unfold(t1);
    if (x) { if (cert_on) { tv_push(&trail, t1); tv_push(&trail, x); } u = x; continue; }
    if (cert_on) tv_push(&trail, t1);
    r = t1; break;
  }
  if (cert_on) cert_chain(trail.v, trail.n);
  srelease(m);
  tstore(&whnfE, &whnfC, isEnv(t), t->id, r);
  return r;
}

/* ---------------- definitional equality ---------------- */
static bool defeqCore(Term *t, Term *s);
static bool ok0(const char *rule, Term *t, Term *s) { if (cert_on) cert_eq(rule, t, s, NULL, 0, NULL, 0, NULL, 0); return true; }
static bool okP(const char *rule, Term *t, Term *s, IVec *P) { if (cert_on) cert_eq(rule, t, s, P->v, P->n, NULL, 0, NULL, 0); return true; }
static bool okVia(Term *a, Term *b, Term *a1, Term *b1) { cert_via(a, b, a1, b1); return true; }

extern bool g_ctrace;
static bool defeq0(Term *t, Term *s) {
  if (g_ctrace) { char *a = term_str(7, t), *b = term_str(7, s); printf("DEFEQ %u %u  %.900s  ==  %.900s\n", t->id, s->id, a, b); free(a); free(b); }
  if (t == s) return true;
  if (t->kind == K_SORT && s->kind == K_SORT) return lv_eq(t->u.l, s->u.l) && ok0("sort", t, s);
  if (t->kind == K_LIT && s->kind == K_LIT) return mpz_cmp(t->u.n, s->u.n) == 0;
  uint32_t rt = repAll(t->id), rs = repAll(s->id);
  if (rt == rs && cert_sameClass(t, s, ufParent)) { cDefeq.h++; return true; }
  /* relevelling: the height constraints of an attempt that fails are dropped */
  long rlm = rl_mark();
  if (rt == rs) { bool b0 = defeqCore(t, s); if (!b0) rl_undo(rlm); return b0; }
  uint64_t key = pair_key(rt < rs ? rt : rs, rt < rs ? rs : rt), v;
  if (im_find(&defeqE, key, &v) || im_find(&defeqC, key, &v)) { cDefeq.h++; return v != 0; }
  cDefeq.m++;
  bool b = defeqCore(t, s);
  if (!b) rl_undo(rlm);
  if (b) {
    { extern void rl_commit(void); rl_commit(); }
    if (envMode(isEnv(t) && isEnv(s)) && ufC.cnt == 0) {
      uint32_t a = repE(t->id), c = repE(s->id);
      if (a != c) { cert_link(a, t, s, ufParent); im_insert(&ufE, a, c); }
    } else {
      uint32_t a = repAll(t->id), c = repAll(s->id);
      if (a != c) { cert_link(a, t, s, ufParent); im_insert(&ufC, a, c); }
    }
  } else {
    if (envMode(isEnv(t) && isEnv(s))) im_insert(&defeqE, key, 0); else im_insert(&defeqC, key, 0);
  }
  return b;
}
bool defeq(Term *t, Term *s) {
  if (!g_ctrace) return defeq0(t, s);
  static int dep = 0; int d0 = dep++; bool r = defeq0(t, s); dep = d0;
  printf("RES %d %u %u %d\n", d0, t->id, s->id, r); return r;
}

static bool binderEq_0(Term *t, Term *v1, Term *b1, Term *s, Term *v2, Term *b2);
/* relevelling: the height constraints of a failed attempt are dropped */
static bool binderEq(Term *t, Term *v1, Term *b1, Term *s, Term *v2, Term *b2) { long rlm = rl_mark(); bool r = binderEq_0(t, v1, b1, s, v2, b2); if (!r) rl_undo(rlm); return r; }
static bool binderEq_0(Term *t, Term *v1, Term *b1, Term *s, Term *v2, Term *b2) {
  if (!defeq(varTy(v1), varTy(v2))) return false;
  Term *x, *c1, *c2;
  if (v1 == v2) { x = v1; c1 = b1; c2 = b2; }
  else if (!fvs_member(varId(v1), s->fvs)) { x = v1; c1 = b1; c2 = inst1(b2, v2, v1); }
  else { x = mkVar(freshId(), varTy(v1), NULL); c1 = inst1(b1, v1, x); c2 = inst1(b2, v2, x); }
  if (!defeq(c1, c2)) return false;
  if (cert_on) {
    int p[2]; p[0] = cert_get(varTy(v1), varTy(v2)); p[1] = cert_get(c1, c2);
    cert_eq("binder", t, s, p, 2, &x, 1, NULL, 0);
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
static bool sameHeadArgs(Term *t, Term *s);
/* recursion on the same large number (hugeFuel) on both sides, at levels written differently: the arguments are
   compared before the recursion is unrolled, as it would be to the end */
static bool fuelRec(Term *t, Term *s) {
  static int nr = -1; if (nr < 0) nr = name_intern("Nat.rec");
  if (!rl_on || t->kind != K_APP || s->kind != K_APP) return false;
  size_t m = smark(); Spine xs = spine(t), ys = spine(s);
  bool r = xs.h->kind == K_CONST && ys.h->kind == K_CONST && xs.h->x == nr && ys.h->x == nr && xs.n == ys.n && xs.n >= 4 && xs.args[3] == ys.args[3];
  if (r) { Term *n = xs.args[3]; r = n->kind == K_CONST || (n->kind == K_LIT && mpz_cmp_ui(n->u.n, 1000) > 0); }
  srelease(m); return r;
}
static bool lazyDelta(Term *t, Term *s);
static bool defeqCore(Term *t, Term *s) {
  tick();
  int q = quick(t, s);
  if (q >= 0) return q;
  Term *ty = tyOf(t);
  if (isProp(ty)) {
    Term *ts = tyOf(s);
    if (!defeq(ty, ts)) return false;
    if (cert_on) {
      size_t m = smark(); IVec P = {0};
      iv_push(&P, cert_get(ty, tyOf(s))); iv_push(&P, tyFact(t)); iv_push(&P, tyFact(s));
      iv_push(&P, tyFact(ty)); iv_push(&P, whnfFact(tyOf(ty)));
      okP("pirr", t, s, &P); srelease(m);
    }
    return true;
  }
  if (fuelRec(t, s) && sameHeadArgs(t, s)) return true;
  Term *t1 = whnfCore(t), *s1 = whnfCore(s);
  if (t1 != t || s1 != s) {
    bool b;
    if (t1 == s1) b = true;
    else { int q2 = quick(t1, s1); b = q2 >= 0 ? q2 : lazyDelta(t1, s1); }
    return b && okVia(t, s, t1, s1);
  }
  return lazyDelta(t1, s1);
}
static bool step(Term *t, Term *s) {
  Term *t1 = whnfCore(t), *s1 = whnfCore(s);
  bool b;
  if (t1 == s1) b = true;
  else { int q = quick(t1, s1); b = q >= 0 ? q : lazyDelta(t1, s1); }
  return b && okVia(t, s, t1, s1);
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
      else { Term *a = xs.args[k], *b = ys.args[k]; r = a == b || repAll(a->id) == repAll(b->id); }
    }
  }
  srelease(m);
  return r;
}
/* Stage model, cumulative level parameters. The stages are cumulative as sets, and for many constants the
   value of the constant applied to its arguments does not depend on the stage chosen for a level parameter
   (Eq, List, a constructor, a recursor, a proof). Such a parameter is cumulative: when two applications of
   the constant to at least cumArity arguments are compared, the heights in that place are not.
   A parameter of a definition is cumulative if, below the leading lambdas of the value, it occurs only in
   cumulative places of sufficiently applied constants (so in no sort); of an inductive type, if the same
   holds for the types of the constructors' fields. Constructors, recursors, the quotient constants,
   theorems and axioms: every parameter, at full arity. */
static void cumMark(Level *l, const int *lps, int n, uint8_t *bad) {
  /* the heights too: the parameters the solver adds (seeds) are in no Lean level */
  if (l->kind == L_DUAL) { cumMark(lv_lean(l), lps, n, bad); cumMark(lv_hgt(l), lps, n, bad); return; }
  size_t m = smark();
  int *ps = NULL; int k = lv_params(l, &ps);   /* in scratch */
  for (int i = 0; i < k; i++) for (int j = 0; j < n; j++) if (ps[i] == lps[j]) bad[j] = 1;
  srelease(m);
}
/* a list of names, separated by commas; @file: from that file (the environment does not keep every character) */
static const char *envNames(const char *v) {
  const char *e = getenv(v); if (!e || *e != '@') return e;
  FILE *f = fopen(e + 1, "rb"); if (!f) { fprintf(stderr, "%s: no file %s\n", v, e + 1); exit(2); }
  fseek(f, 0, SEEK_END); long n = ftell(f); rewind(f);
  char *b = xmalloc(n + 1); n = (long)fread(b, 1, n, f); b[n] = 0; fclose(f);
  while (n > 0 && (b[n - 1] == '\n' || b[n - 1] == '\r')) b[--n] = 0;
  return b;
}
static bool nameIn(const char *q, const char *nm, bool exact);
static bool monoDbg = false;   /* MLCHECK_MONODEBUG=<types>: why a structure does not grow with its level */
static void cumCompute(CDecl *d);
typedef struct { CDecl *self; int selfArity; uint8_t *bad; IMap seen; IMap used; } CumCtx;
static void cumTerm(CumCtx *c, Term *t);
/* MLCHECK_CUM_REL=0: the analysis as it was. On: arguments that the value of an application does not
   depend on are left out (a recursor's motives, those of definitions that only pass them on to such
   places, the arguments of a theorem); and the minor premises of a recursor are functions that are only
   applied, to values that are in the domain at either level, so that a sort as (or at the end of)
   the type of one of their variables does not count */
static bool cumRel(void) { static int on = -1; if (on < 0) { const char *e = getenv("MLCHECK_CUM_REL"); on = !(e && strcmp(e, "0") == 0); } return on; }
static bool cumIrr(CDecl *d, int i) {
  if (!cumRel() || !d) return false;
  if (d->kind == C_THM) return true;
  if (d->kind == C_REC && d->k && (i < d->np + d->nmot || (i >= d->np + d->nmot + d->nmin && i <= d->np + d->nmot + d->nmin + d->ni))) return true;   /* Eq.rec: its minor premise */
  if (d->kind == C_REC) return i >= d->np && i < d->np + d->nmot;
  if (d->kind == C_QUOT) return d->quot == 2 && (i == 2 || i == 4);
  cumCompute(d);   /* asked for here: else the answer would depend on what was checked before */
  return d->cumState == 2 && d->irr && i < d->nirr && d->irr[i];
}
/* the type of a variable that only takes values of both levels' types: a sort at its end is let through */
static void cumDom(CumCtx *c, Term *t) {
  while (t->kind == K_PI) { cumTerm(c, varTy(t->u.c.a)); t = t->u.c.b; }
  if (t->kind != K_SORT) cumTerm(c, t);
}
static int piLen(Term *t) { int n = 0; while (t->kind == K_PI) { n++; t = t->u.c.b; } return n; }
static void cumMinor(CumCtx *c, Term *t, int n) {
  while (n-- > 0 && t->kind == K_LAM) { cumDom(c, varTy(t->u.c.a)); t = t->u.c.b; }
  cumTerm(c, t);
}
/* is the constant d, at the levels ls and with nargs arguments, a proof: its type ends in an element of Prop (the
   motive of a match on a proof, a relation). Then it is the one element of a statement, whatever its levels */
static bool endsInProp(Term *t, CDecl *d, LevelList *ls) {
  while (t && t->kind == K_PI) t = t->u.c.b;
  if (!t || t->kind != K_SORT) return false;
  Level *l = lv_lean(t->u.l);
  if (lv_isZeroL(l)) return true;
  if (l->kind == L_PARAM && d) for (int j = 0; j < d->nlps && j < ls->n; j++) if (d->lps[j] == l->p) return lv_isZeroL(lv_lean(ls->l[j]));
  return false;
}
static bool isProofOf(CDecl *d, LevelList *ls, int nargs) {
  if (!cumRel() || !d || !d->ty || (d->kind != C_DEF && d->kind != C_REC && d->kind != C_OPQ)) return false;
  Term *t = d->ty; int n = 0;
  while (t->kind == K_PI) { t = t->u.c.b; n++; }
  if (nargs < n) return false;
  while (t->kind == K_APP) t = t->u.c.a;
  if (t->kind == K_VAR) return endsInProp(varTy(t), d, ls);
  if (t->kind == K_CONST) { CDecl *r = lookup(t->x); return r && r->ty && endsInProp(r->ty, r, t->u.ls); }
  return false;
}
static void cumConst(CumCtx *c, Term *h, int nargs) {
  CDecl *d = lookup(h->x); LevelList *ls = h->u.ls;
  for (int j = 0; j < ls->n; j++) {
    bool ok;
    if (!d) ok = false;
    else if (d == c->self) ok = nargs >= c->selfArity;
    else if (d->kind == C_THM) ok = true;   /* a proof: the one element of its statement, with any number of arguments */
    else { cumCompute(d); ok = d->cumState == 2 && nargs >= d->cumArity && (j < d->cumN ? d->cum[j] : d->kind == C_THM); }
    if (!ok && monoDbg) printf("[mono]   because of %s level %d (%d arguments, needs %d)\n", name_str(h->x), j, nargs, d ? d->cumArity : -1);
    if (!ok) cumMark(ls->l[j], c->self->lps, c->self->cumN, c->bad);
  }
}
static void cumTerm(CumCtx *c, Term *t) {
  uint64_t v;
  if (!t || im_find(&c->seen, t->id, &v)) return;
  im_insert(&c->seen, t->id, 1);
  switch (t->kind) {
    case K_SORT: cumMark(t->u.l, c->self->lps, c->self->cumN, c->bad); return;
    case K_LIT: return;
    case K_VAR: im_insert(&c->used, varId(t), 1); return;
    case K_PROJ: cumTerm(c, t->u.pj.e); return;
    case K_CONST: cumConst(c, t, 0); return;
    case K_APP: {
      int n = 0; Term *x = t;
      while (x->kind == K_APP) { n++; x = x->u.c.a; }
      if (x->kind == K_CONST && isProofOf(lookup(x->x), x->u.ls, n)) {   /* only which variables it has */
        uint8_t *was = c->bad, *no = xcalloc(c->self->cumN + 1, 1); IMap seen = c->seen;
        im_init(&c->seen, 64); im_insert(&c->seen, t->id, 1); c->bad = no;
        for (Term *y = t; y->kind == K_APP; y = y->u.c.a) cumTerm(c, y->u.c.b);
        im_free(&c->seen); c->seen = seen; c->bad = was; free(no);
        return;
      }
      if (x->kind == K_CONST) cumConst(c, x, n);
      else if (cumRel() && x->kind == K_LAM) cumMinor(c, x, n);
      else cumTerm(c, x);
      CDecl *hd = x->kind == K_CONST ? lookup(x->x) : NULL;
      if (hd && hd == c->self) hd = NULL;
      Term *mt = NULL; int mlo = 0, mhi = 0;   /* a recursor's minor premises and their types */
      if (cumRel() && hd && hd->kind == C_REC) { mlo = hd->np + hd->nmot; mhi = mlo + hd->nmin; mt = hd->ty; }
      int i = n - 1;
      for (x = t; x->kind == K_APP; x = x->u.c.a, i--) {
        if (cumIrr(hd, i)) continue;
        if (mt && i >= mlo && i < mhi) {
          Term *q = mt; for (int j = 0; j < i && q->kind == K_PI; j++) q = q->u.c.b;
          if (q->kind == K_PI) { cumMinor(c, x->u.c.b, piLen(varTy(q->u.c.a))); continue; }
        }
        cumTerm(c, x->u.c.b);
      }
      return;
    }
    default: {   /* a binder: the type (and the value) of its variable, then the body */
      Term *var = t->u.c.a;
      cumTerm(c, varTy(var)); if (varValOpt(var)) cumTerm(c, varValOpt(var));
      cumTerm(c, t->u.c.b);
      return;
    }
  }
}
/* the number of leading binders (of a Pi or lambda chain, at most max of them) up to the last one whose type
   depends on the stage of a level parameter: an application to that many arguments has a value that does
   not, if the rest does not either */
static int cumPrefix(CDecl *d, int selfArity, Term *t, int kind, int max) {
  int n = d->cumN, last = 0;
  uint8_t *tmp = xcalloc(n ? n : 1, 1);
  for (int i = 0; t && t->kind == kind && i < max; i++, t = t->u.c.b) {
    CumCtx c; c.self = d; c.selfArity = selfArity; c.bad = tmp; im_init(&c.seen, 64); im_init(&c.used, 64);
    cumTerm(&c, varTy(t->u.c.a));
    im_free(&c.seen); im_free(&c.used);
    bool any = false;
    for (int j = 0; j < n; j++) if (tmp[j]) { any = true; tmp[j] = 0; }
    if (any) last = i + 1;
  }
  free(tmp);
  return last;
}
/* is nm, or a name in its namespace (exact: only nm), in the comma-separated list q */
static int cumulMode(void);
static bool nameIn(const char *q, const char *nm, bool exact) {
  if (!q) return false;
  while (*q) {
    size_t l = strcspn(q, ",");
    if (l && strncmp(nm, q, l) == 0 && (nm[l] == 0 || (!exact && nm[l] == '.'))) return true;
    q += l; if (*q == ',') q++;
  }
  return false;
}
/* MLCHECK_CUM_STAGETY=<names>: types whose sets grow with the stage as the sorts do (Cardinal: with quotient
   representatives of least rank, qmk_stage and quotS_stage in CIC_Quot.thy): a subset where an inferred type
   meets the expected one, different types elsewhere */
static bool stageTy(int c) { static const char *e; static int i = 0; if (!i) { i = 1; e = envNames("MLCHECK_CUM_STAGETY"); } return e && nameIn(e, name_str(c), true); }
/* the values named under such a type (MLCHECK_CUM_STAGEVAL=<prefixes>) that are elements of it when all their
   arguments are there: the same at every stage. Not functions, instances or statements */
static bool stageVal(CDecl *d) {
  /* MLCHECK_CUM_SAME=<names>: single constants with a hand-made proof that they are the same at every stage
     (Module.rank: a supremum of cardinals bounded by the module's) */
  static const char *same; static int j = 0; if (!j) { j = 1; same = envNames("MLCHECK_CUM_SAME"); }
  if (same && d->selfName >= 0 && d->ty && nameIn(same, name_str(d->selfName), true)) return true;
  /* MLCHECK_CUM_NOT=<names>: values that do depend on the stage (Cardinal.univ, Ordinal.univ: the number of all
     ordinals of a stage); the analysis of definitions is right for them */
  static const char *no; static int k = 0; if (!k) { k = 1; no = envNames("MLCHECK_CUM_NOT"); }
  if (no && d->selfName >= 0 && nameIn(no, name_str(d->selfName), true)) return false;
  static const char *e; static int i = 0; if (!i) { i = 1; e = envNames("MLCHECK_CUM_STAGEVAL"); }
  if (!e || d->selfName < 0 || !d->ty || d->kind != C_DEF || !nameIn(e, name_str(d->selfName), false)) return false;
  Term *t = d->ty; while (t->kind == K_PI) t = t->u.c.b;
  while (t->kind == K_APP) t = t->u.c.a;
  /* a relation between such elements, named .._op (ops.py): also the same at every stage */
  if (t->kind == K_SORT && lv_isZeroL(t->u.l)) { const char *nm = name_str(d->selfName); size_t l = strlen(nm); return l > 3 && strcmp(nm + l - 3, "_op") == 0; }
  return t->kind == K_CONST && stageTy(t->x);
}
static void cumCompute(CDecl *d) {
  if (d->cumState) return;
  d->cumState = 1;

  /* MLCHECK_CUMWHY=<names>: why a definition is not the same at every stage */
  static const char *why; static int wi = 0; if (!wi) { wi = 1; why = getenv("MLCHECK_CUMWHY"); }
  bool w0 = monoDbg; if (why && d->selfName >= 0) { monoDbg = nameIn(why, name_str(d->selfName), true); if (monoDbg) printf("[mono] %s:\n", name_str(d->selfName)); }
  int n = d->nlps; d->cumN = n;
  uint8_t *bad = xcalloc(n ? n : 1, 1);
  CumCtx c; c.self = d; c.bad = bad; c.selfArity = 0; im_init(&c.seen, 256); im_init(&c.used, 256);
  switch (d->kind) {
    case C_DEF: case C_OPQ: {
      Term *t = d->value;
      d->cumArity = cumPrefix(d, 0, t, K_LAM, 1 << 20);
      int nl = 0;
      while (t && t->kind == K_LAM) { t = t->u.c.b; nl++; }
      if (t) cumTerm(&c, t); else memset(bad, 1, n ? n : 1);
      if (t && cumRel()) {
        d->irr = xmalloc(nl ? nl : 1); d->nirr = nl; int q = 0;
        for (Term *u = d->value; u->kind == K_LAM; u = u->u.c.b, q++) { uint64_t v0; d->irr[q] = !im_find(&c.used, varId(u->u.c.a), &v0); }
      }
      break;
    }
    case C_IND: {
      c.selfArity = d->np + d->ni;
      d->cumArity = d->np + d->ni;   /* provisional, for the occurrences of the type in its own signature */
      d->cumArity = cumPrefix(d, d->np + d->ni, d->ty, K_PI, d->np + d->ni);
      c.selfArity = d->cumArity;
      for (int q = 0; q < d->nctors; q++) {
        CDecl *cd = lookup(d->ctors[q]);
        if (!cd) { memset(bad, 1, n ? n : 1); break; }
        /* the constructor has the type's parameters under the same names */
        Term *t = cd->ty;
        if (!t) { memset(bad, 1, n ? n : 1); break; }
        for (int k = 0; k < d->np && t->kind == K_PI; k++) t = t->u.c.b;
        for (; t->kind == K_PI; t = t->u.c.b) cumTerm(&c, varTy(t->u.c.a));
        if (cd->nlps != d->nlps) { memset(bad, 1, n ? n : 1); break; }
        for (int j = 0; j < n; j++) if (cd->lps[j] != d->lps[j]) bad[j] = 1;
      }
      break;
    }
    default: d->cumArity = d->ty ? cumPrefix(d, 0, d->ty, K_PI, 1 << 20) : 1 << 20; break;
  }
  if (why) monoDbg = w0;
  im_free(&c.seen); im_free(&c.used);
  d->cum = xmalloc(n ? n : 1);
  for (int j = 0; j < n; j++) d->cum[j] = !bad[j];
  free(bad);
  d->cumState = 2;
  /* experiment: MLCHECK_CUM_FORCE=<prefix>,... : every place of a definition or type with such a name is cumulative */
  static const char *force; static int fi = 0;
  if (!fi) { fi = 1; force = getenv("MLCHECK_CUM_FORCE"); }
  if (force && d->selfName >= 0 && nameIn(force, name_str(d->selfName), false)) { memset(d->cum, 1, n ? n : 1); d->cumArity = 0; }
  if (stageVal(d)) { memset(d->cum, 1, n ? n : 1); d->cumArity = piLen(d->ty); }
}
/* A structure whose elements at a lower stage are elements at a higher one (CommRingCat: a carrier in Type u with
   its operations): mono[j] if level parameter j occurs in the fields' types only as (or in) the sort that a
   field's type is or ends in, under domains that do not depend on it, or in cumulative places, or as such a
   place of another structure of the kind. Its instances at two levels are compared by <= where an inferred
   type meets the expected one. MLCHECK_CUM_MONO=0: off */
static bool monoOn(void) { static int on = -1; if (on < 0) { const char *e = getenv("MLCHECK_CUM_MONO"); on = !(e && strcmp(e, "0") == 0); } return on; }
static void monoCompute(CDecl *d) {
  if (d->monoState) return;
  d->monoState = 1; int n = d->nlps;
  uint8_t *bad = xcalloc(n ? n : 1, 1);
  if (d->kind != C_IND || d->isRec || d->ni != 0 || !monoOn()) memset(bad, 1, n ? n : 1);
  else {
    cumCompute(d);
    CumCtx c; c.self = d; c.bad = bad; c.selfArity = 0; im_init(&c.seen, 64); im_init(&c.used, 64);
    int cn = c.self->cumN; c.self->cumN = n;
    /* the parameters' own types: the arguments are elements of them at both levels anyway */
    for (int q = 0; q < d->nctors; q++) {
      CDecl *cd = lookup(d->ctors[q]);
      if (!cd || !cd->ty || cd->nlps != n) { memset(bad, 1, n ? n : 1); break; }
      Term *t = cd->ty;
      for (int k = 0; k < d->np && t->kind == K_PI; k++) t = t->u.c.b;
      { const char *e = getenv("MLCHECK_MONODEBUG"); if (e && nameIn(e, name_str(d->selfName), true)) monoDbg = true; }
      for (; t->kind == K_PI; t = t->u.c.b) {
        Term *f = varTy(t->u.c.a);
        if (monoDbg) { char *x = term_str(4, f); printf("[mono] field %.300s\n", x); free(x); }
        while (f->kind == K_PI) { cumTerm(&c, varTy(f->u.c.a)); f = f->u.c.b; }
        if (f->kind == K_SORT) continue;
        int na = 0; Term *h = f; while (h->kind == K_APP) { h = h->u.c.a; na++; }
        CDecl *hd = h->kind == K_CONST ? lookup(h->x) : NULL;
        if (hd && hd != d) monoCompute(hd);
        if (hd && hd != d && hd->monoState == 2) {
          cumCompute(hd);
          for (int j = 0; j < h->u.ls->n; j++) if (!hd->mono[j] && !(hd->cumState == 2 && na >= hd->cumArity && j < hd->cumN && hd->cum[j])) cumMark(h->u.ls->l[j], d->lps, n, bad);
          for (h = f; h->kind == K_APP; h = h->u.c.a) cumTerm(&c, h->u.c.b);
        } else cumTerm(&c, f);
      }
      monoDbg = false;
    }
    c.self->cumN = cn; im_free(&c.seen); im_free(&c.used);
  }
  if (d->selfName >= 0 && stageTy(d->selfName)) memset(bad, 0, n ? n : 1);
  d->mono = xmalloc(n ? n : 1); for (int j = 0; j < n; j++) d->mono[j] = !bad[j];
  { const char *e = getenv("MLCHECK_MONODEBUG"); if (e && nameIn(e, name_str(d->selfName), true)) for (int j = 0; j < n; j++) printf("[mono] %s level %d: %s, cum %d\n", name_str(d->selfName), j, bad[j] ? "no" : "yes", d->cumState == 2 && j < d->cumN ? d->cum[j] : -1); }
  free(bad); d->monoState = 2;
}
/* some level of the type is such a one, and not one it does not depend on at all */
bool tc_monoTy(CDecl *d) {
  if (d->kind != C_IND) return false;
  monoCompute(d); cumCompute(d);
  for (int j = 0; j < d->nlps; j++) if (d->mono[j] && !(d->cumState == 2 && j < d->cumN && d->cum[j])) return true;
  return false;
}
/* two instances of such a type as inferred and expected type: 1 a subset (constraints logged), 0 not, -1 not of the kind */
static int monoSub(Term *wi, Term *we) {
  Term *a = wi, *b = we; int na = 0;
  for (; a->kind == K_APP && b->kind == K_APP; a = a->u.c.a, b = b->u.c.a) na++;
  if (a->kind != K_CONST || b->kind != K_CONST || a->x != b->x || a == b || a->u.ls->n != b->u.ls->n || cumulMode() != 1) return -1;
  CDecl *d = lookup(a->x); if (!d || (!rl_mono && !stageTy(a->x))) return -1;
  monoCompute(d); cumCompute(d);
  bool some = false;
  for (int i = 0; i < a->u.ls->n; i++) if (d->mono[i] && a->u.ls->l[i] != b->u.ls->l[i]) some = true;
  if (!some) return -1;
  long m = rl_mark();
  for (int i = 0; i < a->u.ls->n; i++) {
    Level *x = a->u.ls->l[i], *y = b->u.ls->l[i];
    if (x == y) continue;
    if (!lv_eq_quiet(x, y)) { rl_undo(m); return 0; }
    if (d->mono[i]) { rl_site = a->x; if (lv_hgt(x) != lv_hgt(y)) rl_log(1, lv_hgt(x), lv_hgt(y)); }
    else if (!(d->cumState == 2 && na >= d->cumArity && i < d->cumN && d->cum[i])) { rl_site = a->x; if (!lv_eq(x, y)) { rl_undo(m); return 0; } }
  }
  for (a = wi, b = we; a->kind == K_APP; a = a->u.c.a, b = b->u.c.a) if (!defeq(b->u.c.b, a->u.c.b)) { rl_undo(m); return -1; }
  return 1;
}
static int cumulMode(void) {   /* MLCHECK_RL_CUMUL: unset 0; "all" 2 (experiment: every place); else 1 (the analysis) */
  static int m = -1;
  if (m < 0) { const char *e = getenv("MLCHECK_RL_CUMUL"); m = !e ? 0 : strcmp(e, "all") == 0 ? 2 : 1; }
  return m;
}
/* relevelling, second attempt at a unit whose heights do not fit (rl_alt): two applications of a
   constant at different heights are compared by their definitions first, and only then by
   asking for equal heights; rl_altStrict: the comparison of heads that would ask for them fails */
static bool rl_altStrict = false;
/* asked once: getenv in levelsEqC took up to 40% of the time of some modules */
static bool cumDebug(void) { static int on = -1; if (on < 0) on = getenv("MLCHECK_CUMDEBUG") != NULL; return on; }
/* MLCHECK_CUM_NOTHM has the constant c; kept per constant */
static bool noThm(int c) {
  static const char *e; static int q = 0; if (!q) { q = 1; e = envNames("MLCHECK_CUM_NOTHM"); }
  if (!e) return false;
  static uint8_t *known; static int cap = 0;
  if (c >= cap) { int nc = cap ? cap : 1 << 16; while (nc <= c) nc *= 2; known = xrealloc(known, nc); memset(known + cap, 0, nc - cap); cap = nc; }
  if (!known[c]) known[c] = nameIn(e, name_str(c), true) ? 2 : 1;
  return known[c] == 2;
}
static bool levelsEqC(Term *h, int nargs, LevelList *a, LevelList *b) {
  int n = a->n < b->n ? a->n : b->n;
  int m = rl_on ? cumulMode() : 0;
  CDecl *d = NULL;
  if (m == 1) { d = lookup(h->x); if (d) cumCompute(d); if (d && (d->cumState != 2 || nargs < d->cumArity)) d = NULL; }
  /* MLCHECK_CUM_NOTHM=<names>: constants without a theorem at two levels (an argument's type is a structure that
     grows with the level): equal levels, or equal by their definitions; what uses them is judged as before */
  if (d && d->kind != C_THM) { if (noThm(h->x)) d = NULL; }
  for (int i = 0; i < n; i++) {
    bool quiet = m == 2 || (d && (i < d->cumN ? d->cum[i] : d->kind == C_THM));
    if (m == 1 && !quiet && a->l[i] != b->l[i] && cumDebug()) {
      CDecl *d0 = lookup(h->x);
      fprintf(stderr, "[noncum] %s slot %d args %d arity %d kind %d state %d\n", name_str(h->x), i, nargs, d0 ? d0->cumArity : -1, d0 ? d0->kind : -1, d0 ? d0->cumState : -1);
    }
    if (quiet && a->l[i] != b->l[i] && cumDebug()) fprintf(stderr, "[cum] %s slot %d args %d kind %d\n", name_str(h->x), i, nargs, lookup(h->x) ? lookup(h->x)->kind : -1);
    if (!quiet) { if (rl_altStrict && lv_hgt(a->l[i]) != lv_hgt(b->l[i])) return false; rl_site = h->x; }
    if (!(quiet ? lv_eq_quiet(a->l[i], b->l[i]) : lv_eq(a->l[i], b->l[i]))) return false;
  }
  return a->n == b->n;
}
static bool levelsEq(LevelList *a, LevelList *b) {
  int n = a->n < b->n ? a->n : b->n;
  for (int i = 0; i < n; i++) if (!lv_eq(a->l[i], b->l[i])) return false;
  return a->n == b->n;
}
/* certificates, relevelling: f xs == g ys for the same constant at both heads, args compared. Heads that
   differ (in cumulative places only, see levelsEqC) give the rule cumApp: premises the n argument
   equations, then for the first k = cumArity arguments of each side their typings against the
   constant's binders (constMems); numbers n, k */
static void certHeadArgs(Term *t, Term *s, Spine xs, Spine ys) {
  IVec P = {0};
  if (xs.h == ys.h || !rl_on || !cumulMode()) {
    iv_push(&P, cert_get(xs.h, ys.h));
    for (int j = 0; j < xs.n; j++) iv_push(&P, cert_get(xs.args[j], ys.args[j]));
    okP("congApp", t, s, &P);
    return;
  }
  CDecl *d = lookup(xs.h->x);
  int k = d && d->cumState == 2 ? d->cumArity : 0; if (k > xs.n) k = xs.n;
  for (int j = 0; j < xs.n; j++) iv_push(&P, cert_get(xs.args[j], ys.args[j]));
  iv_cat(&P, constMems(xs.h, xs.args, k));
  iv_cat(&P, constMems(ys.h, ys.args, k));
  int nums[2] = { xs.n, k };
  cert_eq("cumApp", t, s, P.v, P.n, NULL, 0, nums, 2);
}
/* equal but for heights; *req: a place that is not cumulative has different ones */
static bool eqUpTo(IMap *seen, Term *t, Term *s, bool *req) {
  if (t == s) return true;
  if (t->kind != s->kind) return false;
  uint64_t key = pair_key(t->id, s->id), v;
  if (im_find(seen, key, &v)) return v != 0;
  bool r = false;
  switch (t->kind) {
    case K_SORT: r = lv_eq_quiet(t->u.l, s->u.l); if (r) *req = true; break;
    case K_CONST: case K_APP: {
      int n = 0; Term *a = t, *b = s;
      for (; a->kind == K_APP && b->kind == K_APP; a = a->u.c.a, b = b->u.c.a) n++;
      if (a->kind != b->kind) break;
      if (a->kind == K_CONST) {
        if (a->x != b->x || a->u.ls->n != b->u.ls->n) break;
        CDecl *d = lookup(a->x); if (d) cumCompute(d);
        bool ok = true;
        for (int i = 0; ok && i < a->u.ls->n; i++) {
          if (a->u.ls->l[i] == b->u.ls->l[i]) continue;
          ok = lv_eq_quiet(a->u.ls->l[i], b->u.ls->l[i]);
          if (!(d && d->cumState == 2 && n >= d->cumArity && (i < d->cumN ? d->cum[i] : d->kind == C_THM))) *req = true;
        }
        if (!ok) break;
      } else if (!eqUpTo(seen, a, b, req)) break;
      r = true;
      for (a = t, b = s; r && a->kind == K_APP; a = a->u.c.a, b = b->u.c.a) r = eqUpTo(seen, a->u.c.b, b->u.c.b, req);
      break;
    }
    case K_PROJ: r = t->x == s->x && eqUpTo(seen, t->u.pj.e, s->u.pj.e, req); break;
    default: r = false; break;
  }
  im_insert(seen, key, r);
  return r;
}
static bool upTo(Term *t, Term *s, bool *req) { *req = false; if (t == s) return true; IMap m; im_init(&m, 16); bool r = eqUpTo(&m, t, s, req); im_free(&m); return r; }
static int nEqName = -1;
/* second attempt: the value does not depend on argument j (the type of an equation, what cumIrr finds) and
   the two arguments differ in heights only */
static bool irrArg(CDecl *d, int j, Term *a, Term *b) {
  static int off = -1; if (off < 0) off = getenv("MLCHECK_RL_NOIRR") ? 1 : 0;
  if (!rl_alt || off || !d || a == b) return false;
  if (nEqName < 0) nEqName = name_intern("Eq");
  bool q;
  if (!((d->selfName == nEqName && j == 0) || (d->kind == C_DEF && (cumCompute(d), cumIrr(d, j))))) return false;
  return upTo(a, b, &q);
}
/* some argument that counts needs equal heights at a place that is not cumulative */
static bool argsNeedHeights(Term *t, Term *s) {
  size_t m = smark(); Spine xs = spine(t), ys = spine(s); bool r = false;
  if (xs.h->kind == K_CONST && xs.n == ys.n) {
    CDecl *d = lookup(xs.h->x);
    for (int j = 0; !r && j < xs.n; j++) { bool q; if (!irrArg(d, j, xs.args[j], ys.args[j]) && upTo(xs.args[j], ys.args[j], &q) && q) r = true; }
  }
  srelease(m); return r;
}
static bool sameHeadArgs_0(Term *t, Term *s);
/* relevelling: the height constraints of a failed attempt are dropped */
static bool sameHeadArgs(Term *t, Term *s) { long rlm = rl_mark(); bool r = sameHeadArgs_0(t, s); if (!r) rl_undo(rlm); return r; }
static bool sameHeadArgs_0(Term *t, Term *s) {
  size_t m = smark();
  Spine xs = spine(t), ys = spine(s);
  bool r = false;
  if (xs.h->kind == K_CONST && ys.h->kind == K_CONST) {
    r = xs.h->x == ys.h->x && xs.n == ys.n && levelsEqC(xs.h, xs.n, xs.h->u.ls, ys.h->u.ls);
    CDecl *hd = lookup(xs.h->x);
    for (int j = 0; r && j < xs.n; j++) r = irrArg(hd, j, xs.args[j], ys.args[j]) || defeq(xs.args[j], ys.args[j]);
    if (r && cert_on) {
      if (xs.h == ys.h || !rl_on || !cumulMode()) ok0("levels", xs.h, ys.h);
      certHeadArgs(t, s, xs, ys);
    }
  }
  srelease(m);
  return r;
}
static bool sameHeadLevels(Term *t, Term *s) {
  size_t m = smark(); Spine xs = spine(t), ys = spine(s); long rlm = rl_mark();
  bool r = !(xs.h->kind == K_CONST && ys.h->kind == K_CONST && xs.h->x == ys.h->x) || xs.n != ys.n || levelsEqC(xs.h, xs.n, xs.h->u.ls, ys.h->u.ls);
  rl_undo(rlm); srelease(m); return r;
}
static bool stepBoth(Term *t, Term *s) { Term *t2 = unfold(t); Term *s2 = unfold(s); return step(t2, s2) && okVia(t, s, t2, s2); }
static bool stepL(Term *t, Term *s) { Term *t2 = unfold(t); return step(t2, s) && okVia(t, s, t2, s); }
static bool stepR(Term *t, Term *s) { Term *s2 = unfold(s); return step(t, s2) && okVia(t, s, t, s2); }
static bool stuck(Term *t, Term *s);
static bool lazyDelta_0(Term *t, Term *s) {
  Term *x = reduceNat(t);
  if (x) return defeq(x, s) && okVia(t, s, x, s);
  x = reduceNat(s);
  if (x) return defeq(t, x) && okVia(t, s, t, x);
  int ht, hs;
  bool dt = deltaHeight(t, &ht), ds = deltaHeight(s, &hs);
  if (g_ctrace) { Term *a1 = headOf(t), *b1 = headOf(s); printf("LAZY %d %d %d %s %s af %d\n", ht, hs, (int)(dt * 2 + ds), a1->kind == K_CONST ? name_str(a1->x) : "-", b1->kind == K_CONST ? name_str(b1->x) : "-", dt && ds && ht == hs ? argsFirst(ht, t, s) : -1); }
  if (traceOn > 0) { traceL = t; traceR = s; traceWhy = "lazyDelta"; }
  if (!dt && !ds) return stuck(t, s);
  if (dt && !ds) return stepL(t, s);
  if (!dt && ds) return stepR(t, s);
  if (ht < hs) return stepR(t, s);
  if (hs < ht) return stepL(t, s);
  if (rl_alt && argsFirst(ht, t, s)) {
    bool was = rl_altStrict; rl_altStrict = true; bool r = sameHeadLevels(t, s); rl_altStrict = was;
    if (r && !argsNeedHeights(t, s)) return sameHeadArgs(t, s) || stepBoth(t, s);
    long rlm = rl_mark(); if (stepBoth(t, s)) return true; rl_undo(rlm);
    return sameHeadArgs(t, s);
  }
  if (argsFirst(ht, t, s)) return sameHeadArgs(t, s) || stepBoth(t, s);
  return stepBoth(t, s);
}
/* relevelling: two constants of the same height were unfolded together and their bodies differ. The body of an
   abbreviation at two levels (Sum, a type made with Nat.rec) asks for equal levels where the constant itself does not
   depend on them: its arguments are compared, and an abbreviation defined by the other constant is unfolded alone */
static bool lazyDelta(Term *t, Term *s) {
  if (!rl_on || cumulMode() != 1) return lazyDelta_0(t, s);
  long rlm = rl_mark(); if (lazyDelta_0(t, s)) return true;
  int ht, hs; if (!deltaHeight(t, &ht) || !deltaHeight(s, &hs) || ht != hs) return false;
  rl_undo(rlm);
  Term *h1 = headOf(t), *h2 = headOf(s);
  if (h1->x == h2->x) return h1 != h2 && !argsFirst(ht, t, s) && sameHeadArgs(t, s);
  Term *s2 = whnfCore(unfold(s)), *k2 = headOf(s2);
  if (k2->kind == K_CONST && k2->x == h1->x) return step(t, s2) && okVia(t, s, t, s2);
  Term *t2 = whnfCore(unfold(t)), *k1 = headOf(t2);
  if (k1->kind == K_CONST && k1->x == h2->x) return step(t2, s) && okVia(t, s, t2, s);
  return false;
}
static bool stuckWhnf(Term *t, Term *s);
static bool stuck(Term *t, Term *s) {
  if (t->kind == K_CONST && s->kind == K_CONST) {
    if (t->x == s->x && levelsEqC(t, 0, t->u.ls, s->u.ls) && ok0("levels", t, s)) return true;
  } else if (t->kind == K_PROJ && s->kind == K_PROJ) {
    if (t->x == s->x && defeq(t->u.pj.e, s->u.pj.e)) {
      if (cert_on) { int p = cert_get(t->u.pj.e, s->u.pj.e); cert_eq("congProj", t, s, &p, 1, NULL, 0, NULL, 0); }
      return true;
    }
  }
  Term *t2 = whnfCore(t), *s2 = whnfCore(s);
  if (t2 != t || s2 != s) return defeq(t2, s2) && okVia(t, s, t2, s2);
  return stuckWhnf(t, s);
}
static bool appEq_0(Term *t, Term *s);
/* relevelling: the height constraints of a failed attempt are dropped */
static bool appEq(Term *t, Term *s) { long rlm = rl_mark(); bool r = appEq_0(t, s); if (!r) rl_undo(rlm); return r; }
static bool appEq_0(Term *t, Term *s) {
  if (t->kind != K_APP || s->kind != K_APP) return false;
  size_t m = smark();
  Spine xs = spine(t), ys = spine(s);
  /* the same constant at both heads: its levels compared with the number of arguments known (cumulative places) */
  bool cum = rl_on && (!cert_on || cumulMode()) && xs.n == ys.n && xs.h->kind == K_CONST && ys.h->kind == K_CONST && xs.h->x == ys.h->x
             && xs.h != ys.h && levelsEqC(xs.h, xs.n, xs.h->u.ls, ys.h->u.ls);
  bool r = xs.n == ys.n && (cum || defeq(xs.h, ys.h));
  CDecl *hd = xs.h->kind == K_CONST && ys.h->kind == K_CONST && xs.h->x == ys.h->x ? lookup(xs.h->x) : NULL;
  for (int j = 0; r && j < xs.n; j++) r = irrArg(hd, j, xs.args[j], ys.args[j]) || defeq(xs.args[j], ys.args[j]);
  if (r && cert_on) {
    if (cum) certHeadArgs(t, s, xs, ys);
    else {
      IVec P = {0};
      iv_push(&P, cert_get(xs.h, ys.h));
      for (int j = 0; j < xs.n; j++) iv_push(&P, cert_get(xs.args[j], ys.args[j]));
      okP("congApp", t, s, &P);
    }
  }
  srelease(m);
  return r;
}
static bool etaExp_0(Term *t, Term *s);
/* relevelling: the height constraints of a failed attempt are dropped */
static bool etaExp(Term *t, Term *s) { long rlm = rl_mark(); bool r = etaExp_0(t, s); if (!r) rl_undo(rlm); return r; }
static bool etaExp_0(Term *t, Term *s) {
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
  if (cert_on) {
    int p[4]; p[0] = cert_get(ts, w0); p[1] = cert_get(varTy(v), varTy(w)); p[2] = cert_get(c, sx);
    p[3] = tyFact(s);
    cert_eq("eta", t, s, p, 4, &x, 1, NULL, 0);
  }
  return true;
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
        r = defeq(tt, ts);
        for (int j = 0; r && j < nf; j++) r = defeq(mkProj(mono_base(ind), j, t), sp.args[np + j]);
        if (r && cert_on) {
          IVec P = {0};
          iv_push(&P, cert_get(tyOf(t), tyOf(s)));
          for (int j = 0; j < nf; j++) iv_push(&P, cert_get(mkProj(mono_base(ind), j, t), sp.args[np + j]));
          /* for the model, where t is the tuple of its projections as a member of the structure:
             t's type, its whnf S ps, the memberships of ps and of the constructor's arguments */
          iv_push(&P, tyFact(t)); iv_push(&P, whnfFact(tyOf(t)));
          Spine ts = spine(whnf(tyOf(t)));
          IVec sm = constMems(ts.h, ts.args, ts.n), cm = constMems(sp.h, sp.args, sp.n);
          iv_cat(&P, sm); iv_cat(&P, cm);
          int nums[3] = {nf, ts.n, sp.n};
          cert_eq("etaStruct", t, s, P.v, P.n, NULL, 0, nums, 3);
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
          if (cert_on) {
            /* the literal made again, as the SML premise does */
            mpz_t k2; mpz_init(k2); mpz_sub_ui(k2, t->u.n, 1); Term *l2 = mkLit(k2); mpz_clear(k2);
            int p = cert_get(l2, sp.args[0]); cert_eq("natSucc", t, s, &p, 1, NULL, 0, NULL, 0);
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
  if (cert_on) {
    /* for the model, where the structure's type is 1: t's type, its whnf S ps, the memberships of ps */
    size_t m = smark();
    IVec P = {0};
    iv_push(&P, whnfFact(tyOf(t))); iv_push(&P, cert_get(ty, tyOf(s))); iv_push(&P, tyFact(t)); iv_push(&P, tyFact(s));
    Spine ts = spine(ty);
    IVec sm = constMems(ts.h, ts.args, ts.n);
    iv_cat(&P, sm);
    int nums[1] = {ts.n};
    cert_eq("unit", t, s, P.v, P.n, NULL, 0, nums, 1);
    srelease(m);
  }
  return true;
}
static bool stuckWhnf(Term *t, Term *s) {
  return appEq(t, s) || etaExp(t, s) || etaExp(s, t) || etaStruct(t, s) || etaStruct(s, t) ||
         natSucc(t, s) || natSucc(s, t) || unitLike(t, s);
}
/* for a module of Lean's export (implProj in loader.c) */
Term *tc_unfold(Term *t) { return unfold(t); }
/* (fun x y => b) a c d as b[x := a, y := c] d; any other term itself */
Term *tc_headBeta(Term *t) {
  if (headOf(t)->kind != K_LAM || t->kind != K_APP) return t;
  size_t m = smark(); Spine s = spine(t); Term *r = beta(s.h, s.args, s.n); srelease(m); return r;
}
