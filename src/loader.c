/* Reading a module file and checking its declarations (loader.sml). */
#include "expounder.h"
#include "ndjson.h"
#include <io.h>
#include <process.h>

/* ---------------- module arena ---------------- */
typedef struct ABlk { struct ABlk *next; size_t used, size; char data[]; } ABlk;
static ABlk *marena = NULL;
static void *malloc_m(size_t n) {
  n = (n + 15) & ~(size_t)15;
  if (!marena || marena->size - marena->used < n) {
    size_t sz = n > (8u << 20) ? n : (8u << 20);
    ABlk *b = xmalloc(sizeof(ABlk) + sz); b->next = marena; b->used = 0; b->size = sz; marena = b;
  }
  void *r = marena->data + marena->used; marena->used += n; return r;
}
static void marena_free(void) { while (marena) { ABlk *n = marena->next; free(marena); marena = n; } }

/* ---------------- s-expressions ---------------- */
enum { SX_A, SX_I, SX_S, SX_L };
typedef struct Sx { uint8_t k; int n; const char *s; int64_t i; struct Sx **l; } Sx;   /* s: atom/string/digits (n chars) */

static const char *src; static size_t srclen, pos;
static void ws(void) { while (pos < srclen && (src[pos] == ' ' || src[pos] == '\n' || src[pos] == '\r' || src[pos] == '\t' || src[pos] == '\f' || src[pos] == '\v')) pos++; }
static char peekc(void) { return pos < srclen ? src[pos] : ')'; }
static bool isspc(char c) { return c == ' ' || c == '\n' || c == '\r' || c == '\t' || c == '\f' || c == '\v'; }
static Sx *item(void) {
  ws();
  Sx *x = malloc_m(sizeof(Sx));
  char c = peekc();
  if (c == '(') {
    pos++;
    Sx *buf[64]; Sx **items = buf; int n = 0, cap = 64;
    for (;;) {
      ws();
      if (peekc() == ')') { pos++; break; }
      if (n == cap) { Sx **nb = xmalloc(2 * cap * sizeof(Sx *)); memcpy(nb, items, n * sizeof(Sx *)); if (items != buf) free(items); items = nb; cap *= 2; }
      items[n++] = item();
    }
    x->k = SX_L; x->n = n; x->l = malloc_m((n ? n : 1) * sizeof(Sx *)); memcpy(x->l, items, n * sizeof(Sx *));
    if (items != buf) free(items);
  } else if (c == '"') {
    size_t st = pos + 1; pos = st;
    while (pos < srclen && src[pos] != '"') pos++;
    if (pos >= srclen) raise_subscript();
    x->k = SX_S; x->s = src + st; x->n = (int)(pos - st); pos++;
  } else {
    size_t st = pos;
    while (pos < srclen && !isspc(src[pos]) && src[pos] != '(' && src[pos] != ')') pos++;
    x->s = src + st; x->n = (int)(pos - st);
    if (c >= '0' && c <= '9') {
      x->k = SX_I; int64_t v = 0;
      for (size_t q = st; q < pos; q++) v = v * 10 + (src[q] - '0');
      x->i = v;
    } else x->k = SX_A;
  }
  return x;
}
static bool isA(Sx *x, const char *a) { return x->k == SX_A && (int)strlen(a) == x->n && memcmp(x->s, a, x->n) == 0; }
/* a name: "s" or (u bytes...); malloc'd in the module arena */
static char *sx_str(Sx *x) {
  if (x->k == SX_S) { char *r = malloc_m(x->n + 1); memcpy(r, x->s, x->n); r[x->n] = 0; return r; }
  if (x->k == SX_L && x->n >= 1 && isA(x->l[0], "u")) {
    char *r = malloc_m(x->n);
    for (int i = 1; i < x->n; i++) { if (x->l[i]->k != SX_I) raise_fail("name"); r[i - 1] = (char)x->l[i]->i; }
    r[x->n - 1] = 0; return r;
  }
  raise_fail("name expected");
}

/* ---------------- per file ---------------- */
enum { RB, RS, RC, RA, RL, RP, RLET, RN, RJ };
typedef struct {
  uint8_t r; int a, b, c;      /* RC: a = name, b = number of levels, lv = level indices; RJ: a name, b field, c e */
  int *lv; const char *nat; int natn;
  int loose, height;
  int *used; int nused;
  int *lpar; int nlpar;
  Term *closed;
  bool set;
} Expr;
/* a field over Nat or Bool: countably many values, and a stage is closed under countable unions (slam k is regular and
   uncountable), so the family over it needs no larger stage */
static bool overNat(Term *v) { Term *n = whnf(varTy(v)); return n->kind == K_CONST && (strcmp(name_str(n->x), "Nat") == 0 || strcmp(name_str(n->x), "Bool") == 0); }
typedef struct {
  Level **levels; int nlevels, caplevels;
  Expr *ex; int nex, capex;
  IMap openC;
  int *tempIdx; int ntemp, captemp;
} File;

static Level *levelAt(File *f, int64_t i) { if (i < 0 || i >= f->nlevels || !f->levels[i]) raise_subscript(); return f->levels[i]; }
static Expr *exprAt(File *f, int64_t i) { if (i < 0 || i >= f->nex || !f->ex[i].set) raise_subscript(); return &f->ex[i]; }

static void forgetTemp(File *f) {
  im_clear(&f->openC);
  for (int k = 0; k < f->ntemp; k++) {
    Expr *e = &f->ex[f->tempIdx[k]];
    if (e->closed && !isPerm(e->closed)) e->closed = NULL;
  }
  f->ntemp = 0;
}

static void addLevel(File *f, int64_t i, Sx **r, int n) {
  Level *l;
  if (n == 1 && isA(r[0], "zero")) l = lv_zero;
  else if (n == 2 && isA(r[0], "succ") && r[1]->k == SX_I) l = lv_succ(levelAt(f, r[1]->i));
  else if (n == 3 && isA(r[0], "max") && r[1]->k == SX_I && r[2]->k == SX_I) { Level *a = levelAt(f, r[1]->i); l = lv_max(a, levelAt(f, r[2]->i)); }
  else if (n == 3 && isA(r[0], "imax") && r[1]->k == SX_I && r[2]->k == SX_I) { Level *a = levelAt(f, r[1]->i); l = lv_imax(a, levelAt(f, r[2]->i)); }
  else if (n == 2 && isA(r[0], "param")) l = lv_param(name_intern(sx_str(r[1])));
  else raise_fail("bad level");
  if (i >= f->caplevels) {
    int nc = f->caplevels ? 2 * f->caplevels : 1024; while (nc <= i) nc *= 2;
    f->levels = xrealloc(f->levels, nc * sizeof(Level *)); memset(f->levels + f->caplevels, 0, (nc - f->caplevels) * sizeof(Level *)); f->caplevels = nc;
  }
  f->levels[i] = l; if (i >= f->nlevels) f->nlevels = (int)i + 1;
}

/* sorted, distinct int lists in the module arena */
static int *mergeI(const int *a, int na, const int *b, int nb, int *n) {
  int *r = malloc_m((na + nb ? na + nb : 1) * sizeof(int)); int i = 0, j = 0, k = 0;
  while (i < na && j < nb) { if (a[i] < b[j]) r[k++] = a[i++]; else if (b[j] < a[i]) r[k++] = b[j++]; else { r[k++] = a[i++]; j++; } }
  while (i < na) r[k++] = a[i++]; while (j < nb) r[k++] = b[j++];
  *n = k; return r;
}
static int *under(const int *a, int na, int *n) {
  int *r = malloc_m((na ? na : 1) * sizeof(int)); int k = 0;
  for (int i = 0; i < na; i++) if (a[i] != 0) r[k++] = a[i] - 1;
  *n = k; return r;
}
static int *lvp(File *f, int64_t l, int *n) {
  size_t m = smark();
  int *ps; int np = lv_params(levelAt(f, l), &ps);
  int *acc = NULL; int na = 0;
  for (int i = 0; i < np; i++) acc = mergeI(&ps[i], 1, acc, na, &na);
  srelease(m);
  *n = na; return acc;
}
static int imax2(int a, int b) { return a > b ? a : b; }

static void addExpr(File *f, int64_t i, Sx **r, int n) {
  Expr e; memset(&e, 0, sizeof e); e.set = true;
#define I(j) (r[j]->k == SX_I)
  if (n == 2 && isA(r[0], "bvar") && I(1)) {
    e.r = RB; e.a = (int)r[1]->i; e.loose = e.a + 1; e.height = 0;
    e.used = malloc_m(sizeof(int)); e.used[0] = e.a; e.nused = 1;
  } else if (n == 2 && isA(r[0], "sort") && I(1)) {
    e.r = RS; e.a = (int)r[1]->i; e.lpar = lvp(f, e.a, &e.nlpar);
  } else if (n == 3 && isA(r[0], "const") && r[2]->k == SX_L) {
    e.r = RC; e.a = name_intern(sx_str(r[1])); e.b = r[2]->n; e.lv = malloc_m((e.b ? e.b : 1) * sizeof(int));
    for (int k = 0; k < e.b; k++) { if (r[2]->l[k]->k != SX_I) raise_fail("number expected"); e.lv[k] = (int)r[2]->l[k]->i; }
    for (int k = 0; k < e.b; k++) { int nl; int *l = lvp(f, e.lv[k], &nl); e.lpar = mergeI(l, nl, e.lpar, e.nlpar, &e.nlpar); }
  } else if (n == 3 && (isA(r[0], "app") || isA(r[0], "lam") || isA(r[0], "pi")) && I(1) && I(2)) {
    Expr *a = exprAt(f, r[1]->i), *b = exprAt(f, r[2]->i);
    e.a = (int)r[1]->i; e.b = (int)r[2]->i;
    e.lpar = mergeI(a->lpar, a->nlpar, b->lpar, b->nlpar, &e.nlpar);
    if (isA(r[0], "app")) {
      e.r = RA; e.loose = imax2(a->loose, b->loose); e.height = imax2(a->height, b->height);
      e.used = mergeI(a->used, a->nused, b->used, b->nused, &e.nused);
    } else {
      e.r = isA(r[0], "lam") ? RL : RP;
      e.loose = imax2(a->loose, b->loose - 1); e.height = imax2(a->height, b->height + 1);
      int nu; int *u = under(b->used, b->nused, &nu);
      e.used = mergeI(a->used, a->nused, u, nu, &e.nused);
    }
  } else if (n == 5 && isA(r[0], "let") && I(1) && I(2) && I(3)) {
    Expr *a = exprAt(f, r[1]->i), *v = exprAt(f, r[2]->i), *b = exprAt(f, r[3]->i);
    e.r = RLET; e.a = (int)r[1]->i; e.b = (int)r[2]->i; e.c = (int)r[3]->i;
    e.loose = imax2(imax2(a->loose, v->loose), b->loose - 1);
    e.height = imax2(imax2(a->height, v->height), b->height + 1);
    int nl; int *l = mergeI(v->lpar, v->nlpar, b->lpar, b->nlpar, &nl);
    e.lpar = mergeI(a->lpar, a->nlpar, l, nl, &e.nlpar);
    int nu; int *u = under(b->used, b->nused, &nu);
    int nu2; int *u2 = mergeI(v->used, v->nused, u, nu, &nu2);
    e.used = mergeI(a->used, a->nused, u2, nu2, &e.nused);
  } else if (n == 2 && isA(r[0], "natlit") && I(1)) {
    e.r = RN; e.nat = r[1]->s; e.natn = r[1]->n;
  } else if (n == 4 && isA(r[0], "proj") && I(2) && I(3)) {
    Expr *x = exprAt(f, r[3]->i);
    e.r = RJ; e.a = name_intern(sx_str(r[1])); e.b = (int)r[2]->i; e.c = (int)r[3]->i;
    e.loose = x->loose; e.height = x->height; e.lpar = x->lpar; e.nlpar = x->nlpar; e.used = x->used; e.nused = x->nused;
  } else raise_fail("bad expression");
#undef I
  if (i >= f->capex) {
    int nc = f->capex ? 2 * f->capex : 4096; while (nc <= i) nc *= 2;
    f->ex = xrealloc(f->ex, nc * sizeof(Expr)); memset(f->ex + f->capex, 0, (nc - f->capex) * sizeof(Expr)); f->capex = nc;
  }
  f->ex[i] = e; if (i >= f->nex) f->nex = (int)i + 1;
}

/* ---------------- checked constructors ---------------- */
static Term *cApp(Term *f, Term *a) {
  Term *t = lookupApp(f, a);
  if (t) return t;
  Term *tf = tyOf(f);
  Term *w = whnf(tf);
  if (w->kind == K_PI) {
    Term *v = w->u.c.a;
    Term *ta = tyOf(a);
    if (!subtypeT(ta, varTy(v))) {
      Str b; str_init(&b); char *s;
      str_add(&b, "argument type mismatch: ");
      s = term_str(cfg.errDepth - 1, a); str_add(&b, s); free(s);
      str_add(&b, " : "); s = term_str(cfg.errDepth, tyOf(a)); str_add(&b, s); free(s);
      if (getenv("EXPOUND_WHY")) { extern void tc_why(Term *, Term *, int); tc_why(tyOf(a), varTy(v), 0); }
      str_add(&b, " expected "); s = term_str(cfg.errDepth, varTy(v)); str_add(&b, s); free(s);
      str_add(&b, "; argument of "); s = term_str(cfg.errDepth, f); str_add(&b, s); free(s);
      if (cfg.verbose) {
        str_add(&b, "\n   whnf of the type: "); s = term_str(cfg.errDepth, whnf(tyOf(a))); str_add(&b, s); free(s);
        str_add(&b, "\n   whnf expected:    "); s = term_str(cfg.errDepth, whnf(varTy(v))); str_add(&b, s); free(s);
      }
      free(g_exmsg); g_exmsg = b.s; throw_ex(EX_TYPE);
    }
  } else {
    Str b; str_init(&b); str_add(&b, "application of a non-function: ");
    char *s = term_str(4, f); str_add(&b, s); free(s);
    free(g_exmsg); g_exmsg = b.s; throw_ex(EX_TYPE);
  }
  return mkApp(f, a);
}
static Term *cVar(int32_t i, Term *a, Term *vo) {
  Term *t = lookupVar(i, a, vo);
  if (t) return t;
  sortOf(tyOf(a));
  if (vo && !subtypeT(tyOf(vo), a)) err("let value type mismatch");
  return mkVar(i, a, vo);
}
static Term *cPi(Term *v, Term *b) {
  Term *t = lookupPi(v, b);
  if (t) return t;
  sortOf(tyOf(b));
  return mkPi(v, b);
}
static Term *cProj(int s, int i, Term *e) {
  Term *t = lookupProj(s, i, e);
  if (t) return t;
  Term *fty = projType(s, i, e);
  Term *ety = whnf(tyOf(e));
  if (isProp(ety) && !isProp(fty)) err("projection of a proof to data");
  return mkProj(s, i, e);
}
static Term *cConst(int c, Level **ls, int n) {
  CDecl *d = declOf(c);
  if (d->nlps != n) errf("wrong number of levels for %s", name_str(c));
  return mkConstL(c, ls, n);
}

/* ---------------- contexts of conversion ---------------- */
typedef struct Ctx { Term *v; const struct Ctx *tail; } Ctx;
static TLS IMap ctxTab;
static TLS uint32_t ctxCounter = 0;
static uint32_t cell(uint32_t h, uint32_t t) {
  uint64_t k = pair_key(h, t), v;
  if (im_find(&ctxTab, k, &v)) return (uint32_t)v;
  ctxCounter++;
  im_insert(&ctxTab, k, ctxCounter);
  return ctxCounter;
}
static uint32_t usedId(const int *ks, int nks, const Ctx *vars) {
  uint32_t acc = 0; int p = 0, k = 0;
  while (k < nks && vars) {
    if (p == ks[k]) { acc = cell(vars->v->id, acc); k++; }
    p++; vars = vars->tail;
  }
  return acc;
}

static Term *conv1(File *f, int i, const Ctx *ctx);
/* a worker's conversions: its own tables (the file's closed terms of the main thread, all
   permanent while workers run, read) */
static TLS IMap closedW, openCW;
static Term *convW(File *f, int i, const Ctx *ctx) {
  Expr *e = exprAt(f, i); uint64_t v;
  if (e->loose == 0) {
    if (e->closed) return e->closed;
    if (im_find(&closedW, (uint64_t)i, &v)) return (Term *)(uintptr_t)v;
    Term *t = conv1(f, i, NULL);
    im_insert(&closedW, (uint64_t)i, (uint64_t)(uintptr_t)t);
    return t;
  }
  uint64_t key = pair_key((uint32_t)i, usedId(e->used, e->nused, ctx));
  if (im_find(&openCW, key, &v)) return (Term *)(uintptr_t)v;
  Term *t = conv1(f, i, ctx);
  im_insert(&openCW, key, (uint64_t)(uintptr_t)t);
  return t;
}
/* a declaration done before (EXPOUND_DERIVATION_BASE, EXPOUND_ONLY), in a module with others to check:
   its terms are made unchecked too, and the conversions made for it forgotten after it, so that
   no checked declaration takes them */
static bool convDone = false;
static bool hashLate = false;   /* a declaration that failed or waits for ever is only hashed: its constants need not be there */
static int *doneIdx = NULL, nDoneIdx = 0, capDoneIdx = 0;
static Term *conv(File *f, int i, const Ctx *ctx) {
  if (g_worker) return convW(f, i, ctx);
  Expr *e = exprAt(f, i);
  if (e->loose == 0) {
    if (e->closed) { if (!cfg.inProof) promote(e->closed); return e->closed; }
    Term *t = conv1(f, i, NULL);
    e = &f->ex[i];
    if (cfg.inProof) {
      if (!isPerm(t)) {
        if (f->ntemp == f->captemp) { f->captemp = f->captemp ? 2 * f->captemp : 1024; f->tempIdx = xrealloc(f->tempIdx, f->captemp * sizeof(int)); }
        f->tempIdx[f->ntemp++] = i;
      }
    } else promote(t);
    if (convDone) {
      if (nDoneIdx == capDoneIdx) { capDoneIdx = capDoneIdx ? 2 * capDoneIdx : 1024; doneIdx = xrealloc(doneIdx, capDoneIdx * sizeof(int)); }
      doneIdx[nDoneIdx++] = i;
    }
    e->closed = t;
    return t;
  }
  uint64_t key = pair_key((uint32_t)i, usedId(e->used, e->nused, ctx)), v;
  if (im_find(&f->openC, key, &v)) { Term *t = (Term *)(uintptr_t)v; if (!cfg.inProof) promote(t); return t; }
  Term *t = conv1(f, i, ctx);
  if (!cfg.inProof) promote(t);
  im_insert(&f->openC, key, (uint64_t)(uintptr_t)t);
  return t;
}
/* a trusted module's terms are made without checking their applications, binders and projections:
   its declarations are added unchecked (the conversions are shared within a module only, so a
   module with a declaration to check checks them all). EXPOUND_TRUST_CHECKED=1: checked, as before */
extern bool g_trustModule;
static bool unchecked(void) {
  static int off = -1; if (off < 0) off = getenv("EXPOUND_TRUST_CHECKED") ? 1 : 0;
  return (g_trustModule || convDone) && !off && !g_worker;
}
/* With the implementations in place a proposition S is no inductive type, and a projection x.i of a proof x : S ps is
   written without one, as our exporter for .sexp files does: by the projection function, which has an implementation, if S
   has one; else by the recursor of S into Prop, if the fields up to i are proofs: S.rec ps (fun _ => T) (fun fs => fs i) x, T
   the type of field i with the projections before it in this form. NULL: it stays (its structure is data, or it has none) */
static Nd *implNd = NULL;        /* the export whose implementations are put in place */
static TLS bool plainProj = false;   /* in a projection function that has no implementation */
extern Term *tc_unfold(Term *t), *tc_headBeta(Term *t);
static Term *implProj(int s, int i, Term *x) {
  NdDecl *d = nd_decl(implNd, "", s);
  if (plainProj || !d || d->kind != ND_IND || d->ni != 0 || d->nlist != 1) return NULL;
  CDecl *sd = declOf(s); Term *r = sd->ty; while (r->kind == K_PI) r = r->u.c.b;
  if (r->kind == K_SORT && lv_leq(lv_succ(lv_zero), r->u.l)) return NULL;
  Term *ty = tyOf(x);
  for (Term *h; (h = headOf(ty))->kind != K_CONST || h->x != s; ) { Term *w = whnfCore(ty); if (w == ty && !(w = tc_unfold(ty))) return NULL; ty = w; }
  if (!isProp(ty)) return NULL;
  bool un = unchecked(); size_t m = smark(); Spine sp = spine(ty); Term *res = NULL;
#define APP(f_, a_) (un ? mkApp(f_, a_) : cApp(f_, a_))
  int fn = nd_decl(implNd, "Impl.", s) ? nd_projFn(implNd, s, i) : -1;
  if (fn >= 0) {
    declOf(fn); res = mkConst(fn, sp.h->u.ls);
    for (int k = 0; k < sp.n; k++) res = APP(res, sp.args[k]);
    res = APP(res, x); srelease(m); return res;
  }
  int ctor = nd_constName(implNd, d->list[0]); NdDecl *cd = nd_decl(implNd, "", ctor);
  Str b; str_init(&b); str_addf(&b, "%s.rec", name_str(s)); int rec = name_intern(b.s); str_free(&b);
  if (!cd || sp.n != d->np || i >= cd->nf) { srelease(m); return NULL; }
  CDecl *rd = declOf(rec); declOf(ctor);
  Term *t = constType(ctor, sp.h->u.ls);
  for (int k = 0; k < sp.n; k++) { t = whnf(t); if (t->kind != K_PI) { srelease(m); return NULL; } t = inst1(t->u.c.b, t->u.c.a, sp.args[k]); }
  Level **ls = salloc((size_t)(sp.h->u.ls->n + 1) * sizeof(Level *)); int nl = 0;
  if (rd->nlps == sp.h->u.ls->n + 1) ls[nl++] = lv_zero;
  for (int k = 0; k < sp.h->u.ls->n; k++) ls[nl++] = sp.h->u.ls->l[k];
  Term **fs = salloc((size_t)cd->nf * sizeof(Term *)); Term *u = t;
  for (int k = 0; k < cd->nf; k++) { u = whnf(u); if (u->kind != K_PI) { srelease(m); return NULL; } fs[k] = u->u.c.a; u = u->u.c.b; }
  for (int j = 0; j <= i; j++) {
    t = whnf(t); Term *v = t->u.c.a, *T = varTy(v);
    if (!isProp(T)) { srelease(m); return NULL; }
    /* a number free neither in the motive's body nor in the binder's own type: a replay that names variables by their
       numbers cannot discharge x \<in> A if A names another x */
    int32_t id = T->fvs && T->fvs->n ? T->fvs->v[T->fvs->n - 1] + 1 : 1;
    while (fvs_member(id, ty->fvs)) id++;
    Term *mot = mkLam(mkVar(id, ty, NULL), T), *min = fs[j];
    /* the types of its binders with their heads reduced, those of the motives as they are: as Lean's mkLambdaFVars does */
    for (int k = cd->nf - 1; k >= 0; k--) { Term *S = tc_headBeta(varTy(fs[k])), *w = S == varTy(fs[k]) ? fs[k] : mkVar(varId(fs[k]), S, NULL); min = mkLam(w, w == fs[k] ? min : inst1(min, fs[k], w)); }
    res = cConst(rec, ls, nl); for (int k = 0; k < sp.n; k++) res = APP(res, sp.args[k]);
    res = APP(APP(APP(res, mot), min), x);
    t = inst1(t->u.c.b, v, res);
  }
#undef APP
  srelease(m); return res;
}
static Term *conv1(File *f, int i, const Ctx *ctx) {
  Expr e = *exprAt(f, i);
  tick();
  switch (e.r) {
    case RB: { const Ctx *c = ctx; for (int k = 0; k < e.a; k++) { if (!c) raise_subscript(); c = c->tail; } if (!c) raise_subscript(); return c->v; }
    case RS: return mkSort(levelAt(f, e.a));
    case RC: {
      size_t m = smark();
      Level **ls = salloc((e.b ? e.b : 1) * sizeof(Level *));
      for (int k = 0; k < e.b; k++) ls[k] = levelAt(f, e.lv[k]);
      Term *r = hashLate ? mkConstL(e.a, ls, e.b) : cConst(e.a, ls, e.b);
      srelease(m); return r;
    }
    case RA: { Term *a = conv(f, e.a, ctx); Term *b = conv(f, e.b, ctx); return unchecked() ? mkApp(a, b) : cApp(a, b); }
    case RL: case RP: {
      int h = exprAt(f, e.b)->height + 1;
      Term *v = unchecked() ? mkVar(h, conv(f, e.a, ctx), NULL) : cVar(h, conv(f, e.a, ctx), NULL);
      Ctx c2 = { v, ctx };
      Term *b = conv(f, e.b, &c2);
      return e.r == RL ? mkLam(v, b) : unchecked() ? mkPi(v, b) : cPi(v, b);
    }
    case RLET: {
      int h = exprAt(f, e.c)->height + 1;
      Term *ty = conv(f, e.a, ctx);
      Term *val = conv(f, e.b, ctx);
      Term *v = unchecked() ? mkVar(h, ty, val) : cVar(h, ty, val);
      Ctx c2 = { v, ctx };
      return mkLet(v, conv(f, e.c, &c2));
    }
    case RN: {
      char *s = salloc(e.natn + 1); memcpy(s, e.nat, e.natn); s[e.natn] = 0;
      mpz_t z; mpz_init_set_str(z, s, 10); Term *r = mkLit(z); mpz_clear(z); return r;
    }
    case RJ: { Term *x = conv(f, e.c, ctx); if (implNd) { Term *r = implProj(e.a, e.b, x); if (r) return r; } return unchecked() ? mkProj(e.a, e.b, x) : cProj(e.a, e.b, x); }
  }
  return NULL;
}

/* ---------------- declarations ---------------- */
Result *g_results = NULL; int g_nresults = 0, g_capresults = 0;
static void addResult(const char *name, OutKind k, const char *msg, double secs) {
  if (g_nresults == g_capresults) { g_capresults = g_capresults ? 2 * g_capresults : 1024; g_results = xrealloc(g_results, g_capresults * sizeof(Result)); }
  Result *r = &g_results[g_nresults++];
  r->name = xstrdup(name); r->kind = k; r->msg = msg ? xstrdup(msg) : NULL; r->secs = secs;
}

static void checkLps(File *f, const int *lps, int nlps, const int64_t *idxs, int nidx) {
  for (int k = 0; k < nlps; k++) for (int j = 0; j < k; j++) if (lps[j] == lps[k]) errf("universe parameter declared twice: %s", name_str(lps[k]));
  for (int k = 0; k < nidx; k++) {
    Expr *e = exprAt(f, idxs[k]);
    for (int j = 0; j < e->nlpar; j++) {
      int p = e->lpar[j]; bool found = false;
      for (int q = 0; q < nlps; q++) if (lps[q] == p) found = true;
      if (!found) errf("universe parameter not declared: %s", name_str(p));
    }
  }
}
static Term *convType(File *f, int i) { Term *t = conv(f, i, NULL); sortOf(tyOf(t)); return t; }
static int hintHeight(Sx *x) {
  if (isA(x, "abbrev")) return abbrevHeight;
  if (isA(x, "opaque")) return 0;
  if (x->k == SX_I) return (int)x->i + 1;
  return 1;
}
static int *lpsOf(Sx *x, int *n) {
  if (x->k != SX_L) raise_fail("list expected");
  int *r = palloc((x->n ? x->n : 1) * sizeof(int));
  for (int i = 0; i < x->n; i++) r[i] = name_intern(sx_str(x->l[i]));
  *n = x->n; return r;
}

/* waiting declarations */
typedef struct { int c; char *name; Sx *sx; } Pending;
static Pending *pending = NULL; static int npending = 0, cappending = 0;
static Sx **ready = NULL; static int nready = 0, capready = 0, readyHead = 0;

/* the constant that a theorem's name is made from */
static int stageOf(const char *name) {
  size_t n = strlen(name); if (n <= 7 || strcmp(name + n - 7, "._stage") != 0 || !stagesOn()) return -1;
  char *b = xstrdup(name); b[n - 7] = 0; int c = name_intern(b); free(b); return c;
}
/* A definition that is checked early, or waited for, by an equation of an implemented recursor (load_module), and its comparison theorem:
   the theorem stands after it in the module, but the recursor, checked early too, needs it. So it is made ready right after
   its constant, before those that wait for this, if every constant it speaks of has its own theorem by then; if not, it
   keeps its place in the module */
static struct { Sx **decls; bool *done, *eager; IMap *posOf; } early;
static int stagePos(int c) { uint64_t v; return im_find(early.posOf, (uint64_t)stage_thmName(c), &v) ? (int)v : -1; }
static bool stagesDone(IMap *seen, Term *t, int self) {
  if (im_find(seen, t->id, NULL)) return true;
  im_insert(seen, t->id, 1);
  if (t->kind == K_CONST) { int p = t->x == self ? -1 : stagePos(t->x); return p < 0 || early.done[p]; }
  if (t->kind == K_LAM || t->kind == K_PI) { if (!stagesDone(seen, varTy(t->u.c.a), self)) return false; }
  Term *cs[2]; int n = children(t, cs);
  for (int i = 0; i < n; i++) if (!stagesDone(seen, cs[i], self)) return false;
  return true;
}
static Sx *earlyStage(int c, CDecl *d) {
  uint64_t v; if (!early.decls || !stagesOn() || d->kind != C_DEF || !im_find(early.posOf, (uint64_t)c, &v)) return NULL;
  bool asked = early.eager[v]; for (int k = 0; k < npending && !asked; k++) asked = pending[k].c == c;
  if (!asked) return NULL;
  int p = stagePos(c); if (p < 0 || early.done[p]) return NULL;
  IMap seen; im_init(&seen, 64); bool ok = stagesDone(&seen, d->value, c); im_free(&seen);
  if (!ok) return NULL;
  early.done[p] = true; return early.decls[p];
}
static void makeReady(Sx *x) {
  if (nready == capready) { capready = capready ? 2 * capready : 64; ready = xrealloc(ready, capready * sizeof(Sx *)); }
  ready[nready++] = x;
}
static void add(const char *name, int *lps, int nlps, Term *ty, CDecl *d) {
  promote(ty);
  if (d->kind == C_DEF) promote(d->value);
  if (d->kind == C_REC) for (int k = 0; k < d->nrules; k++) promote(d->rules[k].rhs);
  d->lps = lps; d->nlps = nlps; d->ty = ty;
  int c = name_intern(name);
  addDecl(c, d);
  int sc = stageOf(name); if (sc >= 0) stage_setThm(sc, c);
  Sx *es = earlyStage(c, d); if (es) makeReady(es);
  /* the waiting declarations of c, newest first, to the ready queue */
  int k2 = 0;
  Pending *keep = xmalloc((npending ? npending : 1) * sizeof(Pending));
  for (int k = npending - 1; k >= 0; k--) {
    if (pending[k].c == c) {
      makeReady(pending[k].sx);
      free(pending[k].name);
    }
  }
  for (int k = 0; k < npending; k++) if (pending[k].c != c) keep[k2++] = pending[k];
  memcpy(pending, keep, k2 * sizeof(Pending)); npending = k2; free(keep);
}
static CDecl *newDecl(int kind) { CDecl *d = palloc(sizeof(CDecl)); memset(d, 0, sizeof *d); d->kind = kind; d->recInd = -1; return d; }

static IMap groupOf, groups;   /* name -> group; group -> (int list as pointer) */
typedef struct { int *v; int n; } IList;
static IList *block = NULL;
static IList *groupList(int I) {
  uint64_t g, l;
  if (im_find(&groupOf, I, &g) && im_find(&groups, g, &l)) return (IList *)(uintptr_t)l;
  IList *r = palloc(sizeof(IList)); r->v = palloc(sizeof(int)); r->v[0] = I; r->n = 1; return r;
}

/* checks of a constructor type */
typedef struct { IList *blk; IMap seen; } Ment;
static bool ment_go(Ment *m, Term *t) {
  uint64_t v;
  if (im_find(&m->seen, t->id, &v)) return v != 0;
  bool b = false;
  if (t->kind == K_CONST) { for (int i = 0; i < m->blk->n; i++) if (m->blk->v[i] == t->x) b = true; }
  else { Term *cs[2]; int n = children(t, cs); for (int i = 0; i < n && !b; i++) b = ment_go(m, cs[i]); }
  im_insert(&m->seen, t->id, b);
  return b;
}
static bool mentions(Term *t) { size_t mk_ = smark(); Ment m; m.blk = block; im_init_s(&m.seen, 64); bool r = ment_go(&m, t); srelease(mk_); return r; }
static bool isBlockApp(Term *t) { Term *h = headOf(t); if (h->kind != K_CONST) return false; for (int i = 0; i < block->n; i++) if (block->v[i] == h->x) return true; return false; }
static void positive(Term *t) {
  for (;;) {
    if (!mentions(t)) return;
    Term *w = whnf(t);
    if (w->kind == K_PI) { if (mentions(varTy(w->u.c.a))) err("non-positive occurrence"); t = w->u.c.b; continue; }
    Term *t2 = whnf(t);
    if (isBlockApp(t2)) {
      size_t m = smark(); Spine s = spine(t2);
      for (int k = 0; k < s.n; k++) if (mentions(s.args[k])) err("inductive in an argument of itself");
      srelease(m);
    }
    return;
  }
}
static void checkCtor(Term *ty, int I, int np, int nf) {
  CDecl *d = declOf(I);
  block = groupList(I);
  if (d->kind != C_IND) err("constructor of a non-inductive");
  int ini = d->ni; Level *level = d->level;
  bool isPropI = lv_isZeroL(level);
  Term *t = ty, *ity = d->ty;
  int k = 0;
  size_t m = smark();
  Term **params = salloc((np ? np : 1) * sizeof(Term *)); int nparams = 0;
  for (;;) {
    Term *w = whnf(t);
    if (w->kind == K_PI) {
      Term *v = w->u.c.a, *b = w->u.c.b;
      if (k < np) {
        Term *wi = whnf(ity);
        if (wi->kind != K_PI) err("inductive has fewer parameters");
        if (!defeq(varTy(v), varTy(wi->u.c.a))) err("constructor parameter differs from the inductive's");
        ity = inst1(wi->u.c.b, wi->u.c.a, v);
        if (nparams < np) params[nparams++] = v;
        t = b; k++;
      } else {
        Level *u = sortOf(tyOf(varTy(v)));
        if (!isPropI && !lv_leq(u, level)) err("field in a too large universe");
        if (stagesOn() && !strictOn() && !isPropI) {
          /* the stage model: the inductive type is made of dependent pairs and trees. A field that the types of
             later fields depend on is strictly below the type, unless those are all strictly below the field (the
             family is then bounded in its stage); so are the domains of a recursive argument (the branching) */
          Term *taint[64]; int nt = 0; taint[nt++] = v;
          bool below = true, any = false;
          for (Term *tt = b; tt->kind == K_PI; tt = tt->u.c.b) {
            Term *dv = tt->u.c.a; bool hit = false;
            for (int q = 0; q < nt && !hit; q++) hit = fvs_member(varId(taint[q]), varTy(dv)->fvs);
            if (!hit) continue;
            if (nt < 64) taint[nt++] = dv; else below = false;
            Level *w = sortOf(tyOf(varTy(dv)));
            if (lv_isZeroL(w) || mentions(varTy(dv))) continue;
            any = true;
            if (!lv_leq(lv_succ(w), u)) below = false;
          }
          if (any && !below && !overNat(v) && !lv_leq(lv_succ(u), level)) err("a field that later fields depend on is not below the type (stages)");
          Term *ft = whnf(varTy(v));
          if (ft->kind == K_PI && mentions(ft))
            for (; ft->kind == K_PI; ft = whnf(ft->u.c.b))
              if (!lv_leq(lv_succ(sortOf(tyOf(varTy(ft->u.c.a)))), level)) err("the branching of an inductive type is not below it (stages)");
        }
        positive(varTy(v));
        t = b; k++;
      }
      continue;
    }
    Term *r = whnf(t);
    Spine s = spine(r);
    if (k != np + nf) err("wrong number of fields");
    if (s.h->kind != K_CONST) err("constructor result is not the inductive");
    if (s.h->x != I) err("constructor returns another type");
    LevelList *ls = s.h->u.ls;
    bool lok = true;
    int nl = ls->n < d->nlps ? ls->n : d->nlps;
    for (int q = 0; q < nl && lok; q++) lok = lv_eq(ls->l[q], lv_param(d->lps[q]));
    if (!lok || ls->n != d->nlps) err("constructor result: universe levels");
    if (s.n != np + ini) err("constructor result: arity");
    bool pok = true;
    for (int q = 0; q < np && pok; q++) pok = q < nparams && s.args[q] == params[q];
    if (!pok || nparams != np) err("constructor result: parameters");
    for (int q = np; q < s.n; q++) if (mentions(s.args[q])) err("constructor result: index mentions the inductive");
    break;
  }
  srelease(m);
}
static Level *resultLevel(Term *ty, int n) {
  int k = 0;
  for (;;) {
    Term *w = whnf(ty);
    if (w->kind == K_PI) { ty = w->u.c.b; k++; continue; }
    if (w->kind == K_SORT) { if (k == n) return w->u.l; err("inductive: arity"); }
    err("inductive type does not end in a sort");
  }
}

static void dropProofTier(File *f) { clearTemp(); clearCaches(); forgetTemp(f); }

static IList *recBlock(const char *name) {
  size_t n = strlen(name);
  char *base;
  if (n >= 4 && strcmp(name + n - 4, ".rec") == 0) { base = salloc(n - 3); memcpy(base, name, n - 4); base[n - 4] = 0; }
  else {
    size_t p = n; while (p > 0 && name[p - 1] >= '0' && name[p - 1] <= '9') p--;
    if (p >= 5 && strncmp(name + p - 5, ".rec_", 5) == 0) { base = salloc(p - 4); memcpy(base, name, p - 5); base[p - 5] = 0; }
    else errf("recursor name %s", name);
  }
  return groupList(name_intern(base));
}

static void derivationStatement(const char *name, const char *kind, int *lps, int nlps, Term *t) {
  if (derivation_on && !derivation_isDone(name)) {
    /* the replay walks an inductive type's and a constructor's typing as pi facts */
    bool st = strcmp(kind, "ind") == 0 || strcmp(kind, "ctor") == 0;
    if (st) g_noInfer++;
    int r = tyFact(t);
    if (st) g_noInfer--;
    derivation_decl(name, kind, lps, nlps, t, NULL, &r, 1);
  }
}
static void derivationStruct(const char *name, const CDecl *d) { if (derivation_on && !derivation_isDone(name)) derivation_struct(name, d); }
static void derivationValue(const char *name, const char *kind, int *lps, int nlps, Term *t, Term *value) {
  if (derivation_on && !derivation_isDone(name)) {
    int r[3]; r[0] = tyFact(value); r[1] = stagesOn() ? subFactUp(tyOf(value), t) : derivation_get(tyOf(value), t); r[2] = tyFact(t);
    derivation_decl(name, kind, lps, nlps, t, value, r, 3);
  }
}

/* ---------------- the stage model: theorems for constants at different levels (stages.c) ---------------- */
/* EXPOUND_STAGE_NEED=<file>: the theorems wanted, as lines of the export, each group after a line (after "constant"):
   the terms, numbered from 0 through the file, and the declaration. tools/stage_merge.py puts them into the modules */
static FILE *expOut = NULL; static IMap expLvM, expClosed, expOpenM, expVar; static bool expInit = false;
static long expNL = 0, expNE = 0;
#define EXP_ABSENT UINT64_MAX
static long expLevel(Level *l) {
  uint64_t v;
  if (im_find(&expLvM, (uint64_t)l->id, &v)) return (long)v;
  long a = -1, b = -1;
  switch (l->kind) {
    case L_SUCC: a = expLevel(l->a); break;
    case L_MAX: case L_IMAX: a = expLevel(l->a); b = expLevel(l->b); break;
    default: break;
  }
  long i = expNL++;
  switch (l->kind) {
    case L_ZERO: fprintf(expOut, "(L %ld zero)\n", i); break;
    case L_SUCC: fprintf(expOut, "(L %ld succ %ld)\n", i, a); break;
    case L_MAX: fprintf(expOut, "(L %ld max %ld %ld)\n", i, a, b); break;
    case L_IMAX: fprintf(expOut, "(L %ld imax %ld %ld)\n", i, a, b); break;
    default: fprintf(expOut, "(L %ld param \"%s\")\n", i, name_str(l->p));
  }
  im_insert(&expLvM, (uint64_t)l->id, (uint64_t)i);
  return i;
}
static long expLv(Level *l) { return expLevel(l); }
static uint64_t expMix(uint64_t h, uint64_t x) { h ^= x + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2); h *= 0xff51afd7ed558ccdULL; h ^= h >> 33; return h; }
static long expVarLevel(int32_t x) {
  uint64_t v;
  if (!im_find(&expVar, (uint64_t)(uint32_t)x, &v) || v == EXP_ABSENT) raise_fail("export: a free variable");
  return (long)v;
}
/* variables to de Bruijn indices; a closed node is written once, an open one once per assignment of
   indices to its free variables */
static long expTerm(Term *t, long depth) {
  uint64_t v, key = 0; bool closed = fvs_len(t->fvs) == 0;
  if (closed) { if (im_find(&expClosed, (uint64_t)t->id, &v)) return (long)v; }
  else {
    key = expMix(0x51ed270b, t->id);
    for (int k = 0; k < t->fvs->n; k++) key = expMix(key, (uint64_t)(depth - expVarLevel(t->fvs->v[k])));
    if (im_find(&expOpenM, key, &v)) return (long)v;
  }
  long a = -1, b = -1, c = -1, i;
  switch (t->kind) {
    case K_SORT: a = expLv(t->u.l); i = expNE++; fprintf(expOut, "(E %ld sort %ld)\n", i, a); break;
    case K_CONST: {
      int n = t->u.ls->n; long *ls = xmalloc((n ? n : 1) * sizeof(long));
      for (int k = 0; k < n; k++) ls[k] = expLv(t->u.ls->l[k]);
      i = expNE++; fprintf(expOut, "(E %ld const \"%s\" (", i, name_str(t->x));
      for (int k = 0; k < n; k++) fprintf(expOut, k ? " %ld" : "%ld", ls[k]);
      fputs("))\n", expOut); free(ls); break;
    }
    case K_VAR: i = expNE++; fprintf(expOut, "(E %ld bvar %ld)\n", i, depth - 1 - expVarLevel(t->x)); break;
    case K_APP: a = expTerm(t->u.c.a, depth); b = expTerm(t->u.c.b, depth); i = expNE++; fprintf(expOut, "(E %ld app %ld %ld)\n", i, a, b); break;
    case K_LAM: case K_PI: case K_LET: {
      Term *x = t->u.c.a;
      a = expTerm(varTy(x), depth);
      if (t->kind == K_LET) c = expTerm(varVal(x), depth);
      uint64_t old; bool had = im_find(&expVar, (uint64_t)(uint32_t)varId(x), &old);
      im_update(&expVar, (uint64_t)(uint32_t)varId(x), (uint64_t)depth);
      b = expTerm(t->u.c.b, depth + 1);
      im_update(&expVar, (uint64_t)(uint32_t)varId(x), had ? old : EXP_ABSENT);
      i = expNE++;
      if (t->kind == K_LET) fprintf(expOut, "(E %ld let %ld %ld %ld 0)\n", i, a, c, b);
      else fprintf(expOut, "(E %ld %s %ld %ld)\n", i, t->kind == K_LAM ? "lam" : "pi", a, b);
      break;
    }
    case K_LIT: i = expNE++; fprintf(expOut, "(E %ld natlit ", i); mpz_out_str(expOut, 10, t->u.n); fputs(")\n", expOut); break;
    case K_PROJ: a = expTerm(t->u.pj.e, depth); i = expNE++; fprintf(expOut, "(E %ld proj \"%s\" %d %ld)\n", i, name_str(t->u.pj.s), t->x, a); break;
    default: raise_fail("export: term");
  }
  if (closed) im_insert(&expClosed, (uint64_t)t->id, (uint64_t)i); else im_insert(&expOpenM, key, (uint64_t)i);
  return i;
}
static void stageWrite(int c, const char *kind, const char *name, int *lps, int nlps, Term *t, Term *value) {
  if (!expInit) { im_init(&expLvM, 1024); im_init(&expClosed, 1024); im_init(&expOpenM, 1024); im_init(&expVar, 64); expInit = true; }
  /* by node: the nodes of the proof tier do not outlive the declaration */
  im_clear(&expClosed); im_clear(&expOpenM); im_clear(&expVar);
  fprintf(expOut, "(after \"%s\")\n", name_str(c));
  long ty = expTerm(t, 0), v = value ? expTerm(value, 0) : -1;
  fprintf(expOut, "(%s \"%s\" (", kind, name);
  for (int k = 0; k < nlps; k++) fprintf(expOut, k ? " \"%s\"" : "\"%s\"", name_str(lps[k]));
  if (value) fprintf(expOut, ") %ld %ld)\n", ty, v); else fprintf(expOut, ") %ld)\n", ty);
}
static int stageOk = 0, stageBad = 0;
/* the types that the Isabelle side has by definitions of the model */
static bool stageNative1(const char *n) {
  static const char *pre[] = {"Nat", "Eq", "Bool", "List", "Acc", "WType", "Quot", "PEmpty", NULL};
  static const char *suf[] = {"", ".rec", ".zero", ".succ", ".refl", ".nil", ".cons", ".true", ".false", ".intro", ".mk", ".lift", ".ind", NULL};
  if (strcmp(n, "Classical.choice") == 0) return true;
  for (int i = 0; pre[i]; i++) { size_t l = strlen(pre[i]); if (strncmp(n, pre[i], l) == 0) for (int k = 0; suf[k]; k++) if (strcmp(n + l, suf[k]) == 0) return true; }
  return false;
}
/* a definition among them (Quot.rec) is none of the model: its theorem has a proof */
bool stage_native(int c) { CDecl *d = lookup(c); return (stageNative1(name_str(c)) && !(d && d->kind == C_DEF)) || stage_isVal(c); }
/* c's theorem made, checked and written */
static bool stageThm(int c) {
  const char *why = NULL; volatile bool ok = false;
  g_deadline = now_sec() + cfg.declTime; g_has_deadline = true; cfg.declNodes = 0; tc_declReset();
  const char *name = name_str(stage_thmName(c)); bool native = stage_native(c);
  Handler h;
  if (TRY(h)) {
    int *lps, nlps; Term *value;
    Term *t = stage_theorem(c, &lps, &nlps, &value);
    if (!t) why = "no theorem";
    else {
      ok = stage_check(c, native); if (!ok) why = "the two sides are not equal";
      if (ok) stageWrite(c, native ? "axiom" : "thm", name, lps, nlps, t, native ? NULL : value);
    }
    try_pop(&h);
  } else {
    cfg.inProof = false; stage_setSelf(-1); ok = false;
    if (g_ex != EX_TYPE && g_ex != EX_TIMEOUT && g_ex != EX_UNKNOWN) rethrow();
    why = g_ex == EX_TIMEOUT ? "timeout" : g_ex == EX_UNKNOWN ? name_str(g_exconst) : g_exmsg ? g_exmsg : "?";
  }
  g_has_deadline = false;
  if (ok) stageOk++; else { stageBad++; printf("    %s: FAIL %.400s\n", name, why); fflush(stdout); }
  return ok;
}
/* at the end: the theorems of the constants that were compared at different levels, and of those that these need */
void stage_finish(void) {
  const char *out = getenv("EXPOUND_STAGE_NEED"); if (!stagesOn() || !out) return;
  expOut = fopen(out, "wb"); if (!expOut) { printf("cannot write EXPOUND_STAGE_NEED\n"); return; }
  int *v, n = 0;
  for (; n < stage_wanted(&v); n++) {
    stageThm(v[n]);
    if ((long)tempCount() > cfg.tempLimit || (long)cacheEntries() > cfg.tempLimit) { clearTemp(); clearCaches(); }
  }
  fclose(expOut); expOut = NULL;
  printf("stage theorems: %d constants, %d hold, %d do not\n", n, stageOk, stageBad);
}

/* inProof: what is built and cached meanwhile is of the proof tier */
typedef struct { File *f; Term *t; Term *value; const char *name; int *lps; int nlps; } ThmCtx;

typedef struct {
  File *f; Sx *sx; Sx **l; int n; const char *kind; char *name; int *lps; int nlps; bool done;
} DeclCtx;

static void addAnyway(File *f, const char *name, int *lps, int nlps, int tyi, CDecl *d) {
  Handler h;
  if (TRY(h)) { Term *t = convType(f, tyi); add(name, lps, nlps, t, d); try_pop(&h); }
  else { if (g_ex != EX_TYPE && g_ex != EX_TIMEOUT && g_ex != EX_UNKNOWN) rethrow(); }
}

/* ---------------- threads: the proofs of theorems, checked by workers at the module's end ----------------
   A theorem's statement is added as it comes; its proof waits (O_QUEUED). At the end the main
   thread drops its proof tier (the file's closed terms are then all permanent) and the workers
   check the proofs, the environment read-only; their records are merged in the order of the
   module, a failed proof checked again by the main thread with its caches dropped, as run does */
typedef struct {
  char *name; int *lps; int nlps; Term *t; int vi;
  OutKind out; char *msg; double dt; int ex; bool fatal;
  int w; long long off0, off1;
  long stops[4];   /* a worker's timeouts by cause (stack, node, Nat, heap), added to the main thread's */
  bool retry;      /* checked again alone, after it was stopped at a limit (stoppedAtLimit) */
} PJob;
static PJob *pjobs = NULL; static int npj = 0, cappj = 0;
extern TLS long tc_proofSeq;   /* the place of the theorem whose proof is checked: its statement is there already (tc.c) */
static void queueProof(const char *name, int *lps, int nlps, Term *t, int vi) {
  if (npj == cappj) { cappj = cappj ? 2 * cappj : 256; pjobs = xrealloc(pjobs, cappj * sizeof(PJob)); }
  PJob *j = &pjobs[npj++]; memset(j, 0, sizeof *j);
  j->name = xstrdup(name); j->lps = lps; j->nlps = nlps; j->t = t; j->vi = vi;
  derivation_keepTerm(t);
}

/* a constant of the expression that is not declared yet (-1: none). A module can list a theorem
   before a constant that only its proof names: the theorem then waits for it as a declaration
   waits for a constant of its type (O_DEFERRED), so that the declarations are added, and their
   derivations written, in an order in which each one has all it rests on before it */
static int firstUnknown(File *f, int root) {
  IMap seen; im_init(&seen, 1024);
  int cap = 1024, n = 0, res = -1; int *st = xmalloc(cap * sizeof(int));
  st[n++] = root;
  while (n > 0) {
    int i = st[--n];
    if (im_find(&seen, (uint64_t)i, NULL)) continue;
    im_insert(&seen, (uint64_t)i, 1);
    Expr *e = exprAt(f, i);
    if (e->r == RC) { if (!lookup(e->a)) { res = e->a; break; } continue; }
    if (n + 3 > cap) { cap *= 2; st = xrealloc(st, cap * sizeof(int)); }
    if (e->r == RA || e->r == RL || e->r == RP) { st[n++] = e->a; st[n++] = e->b; }
    else if (e->r == RLET) { st[n++] = e->a; st[n++] = e->b; st[n++] = e->c; }
    else if (e->r == RJ) st[n++] = e->c;
  }
  free(st); im_free(&seen);
  return res;
}

/* ---------------- the quotient's constants ---------------- */
/* Lean's kernel makes the types of Quot, Quot.mk, Quot.lift and Quot.ind itself; here the declared ones are compared
   with those, written as patterns: P type body, A function argument, a digit the variable bound so many binders
   further out, S a sort, Q Quot, M Quot.mk, E Eq, each of the last four with its level: 0, u or v (the first and the
   second level parameter). No term is made */
typedef struct Bound { Term *v; const struct Bound *out; } Bound;
static bool likeLevel(char c, Level *l, const int *lps) { return c == '0' ? lv_isZero(l) : lv_eq(l, lv_param(lps[c - 'u'])); }
static bool likePat(const char **p, Term *t, const Bound *bs, const int *lps) {
  char c = *(*p)++;
  if (c == 'P') { if (t->kind != K_PI) return false; Term *v = t->u.c.a; Bound b = { v, bs }; return likePat(p, varTy(v), bs, lps) && likePat(p, t->u.c.b, &b, lps); }
  if (c == 'A') return t->kind == K_APP && likePat(p, t->u.c.a, bs, lps) && likePat(p, t->u.c.b, bs, lps);
  if (c >= '0' && c <= '9') { for (; c > '0' && bs; c--) bs = bs->out; return bs && t == bs->v; }
  char l = *(*p)++;
  if (c == 'S') return t->kind == K_SORT && likeLevel(l, t->u.l, lps);
  return t->kind == K_CONST && t->x == name_intern(c == 'Q' ? "Quot" : c == 'M' ? "Quot.mk" : "Eq") && t->u.ls->n == 1 && likeLevel(l, t->u.ls->l[0], lps);
}
static bool likeType(const char *p, Term *t, const int *lps) { return likePat(&p, t, NULL, lps) && *p == 0; }
static void checkQuot(int k, Term *t, const int *lps, int nlps) {
  static const char *const pats[] = {
    "PSuPP0P1S0Su",                                /* {a : Sort u} (r : a -> a -> Prop) : Sort u */
    "PSuPP0P1S0P1AAQu21",                          /* {a} (r) (x : a) : Quot r */
    "PSuPP0P1S0PSvPP21PP3P4PAA410AAAEv4A32A31PAAQu433",   /* {a r} {b : Sort v} (f : a -> b) (h : forall x y, r x y -> f x = f y) (q : Quot r) : b */
    "PSuPP0P1S0PPAAQu10S0PP2A1AAAMu320PAAQu32A20" };      /* {a r} {b : Quot r -> Prop} (h : forall x, b (Quot.mk r x)) (q : Quot r) : b q */
  if (nlps != (k == 2 ? 2 : 1) || !likeType(pats[k], t, lps)) err("not the type that Lean gives this constant");
  if (k != 2) return;
  /* the condition on f is an equation only if Eq is Lean's */
  CDecl *e = declOf(name_intern("Eq")), *r = declOf(name_intern("Eq.refl"));
  if (e->kind != C_IND || e->nlps != 1 || e->np != 2 || e->ni != 1 || e->nctors != 1 || e->ctors[0] != name_intern("Eq.refl") || !likeType("PSuP0P1S0", e->ty, e->lps) ||
      r->kind != C_CTOR || r->ind != name_intern("Eq") || r->nlps != 1 || r->np != 2 || r->nf != 0 || !likeType("PSuP0AAAEu100", r->ty, r->lps)) err("Eq is not Lean's");
}

/* ---------------- EXPOUND_HASHES=<file>: the content of each declaration as a number ----------------
   a line for each: its kind, its name, a hash of its level parameters, type, value and numbers, up to the names of bound
   variables; for the comparison of two exports, whatever their form (with "trusted" lines nothing is checked). At the end a
   line for each export of Lean that was read: export, its path, sha256:<of the file>, and the settings. A run that ends
   early writes none.
   EXPOUND_HASHES_BETA=1: the types of binders with their heads reduced, as our .sexp exporter leaves all those of a value
   in which it has rewritten a projection */
static FILE *hashOut = NULL; static bool hashBeta = false;
static uint64_t hName(int c) { const char *s = name_str(c); uint64_t h = 1469598103934665603ULL; for (; *s; s++) h = (h ^ (unsigned char)*s) * 1099511628211ULL; return mix64(h); }
static uint64_t hTwo(uint64_t a, uint64_t b) { return mix64(a * 0x9E3779B97F4A7C15ULL + b + 1); }
static uint64_t hLevel(Level *l) {
  uint64_t h = mix64(l->kind + 11);
  if (l->kind == L_PARAM) return hTwo(h, hName(l->p));
  if (l->a) h = hTwo(h, hLevel(l->a));
  if (l->b) h = hTwo(h, hLevel(l->b));
  return h;
}
typedef struct { IMap depth, memo; int n; } HCtx;   /* depth: a variable's id -> how many binders are outside its own */
static uint64_t hTerm(HCtx *c, Term *t);
static uint64_t hUnder(HCtx *c, Term *v, Term *b) {
  uint64_t old = 0; bool had = im_find(&c->depth, (uint64_t)(uint32_t)varId(v), &old); im_update(&c->depth, (uint64_t)(uint32_t)varId(v), (uint64_t)c->n++);
  uint64_t h = hTerm(c, b); c->n--; im_update(&c->depth, (uint64_t)(uint32_t)varId(v), had ? old : UINT32_MAX); return h;
}
static uint64_t hTerm(HCtx *c, Term *t) {
  uint64_t key = t->id, v, h = mix64(t->kind + 101);
  if (t->kind != K_VAR) { for (int k = 0; k < fvs_len(t->fvs); k++) { if (!im_find(&c->depth, (uint64_t)(uint32_t)t->fvs->v[k], &v)) v = UINT32_MAX; key = hTwo(key, (uint64_t)c->n - v); } if (im_find(&c->memo, key, &v)) return v; }
  switch (t->kind) {
    case K_SORT: h = hTwo(h, hLevel(t->u.l)); break;
    case K_CONST: h = hTwo(h, hName(t->x)); for (int k = 0; k < t->u.ls->n; k++) h = hTwo(h, hLevel(t->u.ls->l[k])); break;
    case K_VAR: return hTwo(h, im_find(&c->depth, (uint64_t)(uint32_t)t->x, &v) ? (uint64_t)c->n - v : 0);
    case K_APP: h = hTwo(h, hTerm(c, t->u.c.a)); h = hTwo(h, hTerm(c, t->u.c.b)); break;
    case K_LIT: { char *s = mpz_get_str(NULL, 62, t->u.n); for (char *q = s; *q; q++) h = hTwo(h, (uint64_t)*q); free(s); break; }
    case K_PROJ: h = hTwo(hTwo(h, hName(t->u.pj.s)), (uint64_t)t->x); h = hTwo(h, hTerm(c, t->u.pj.e)); break;
    default: { Term *w = t->u.c.a; h = hTwo(h, hTerm(c, hashBeta ? tc_headBeta(varTy(w)) : varTy(w))); if (varValOpt(w)) h = hTwo(h, hTerm(c, varValOpt(w))); h = hTwo(h, hUnder(c, w, t->u.c.b)); }
  }
  im_insert(&c->memo, key, h); return h;
}
static uint64_t hSx(Sx *x) {
  uint64_t h = 7;
  if (x->k == SX_L && !(x->n && isA(x->l[0], "u"))) { for (int k = 0; k < x->n; k++) h = hTwo(h, hSx(x->l[k])); return h; }
  return x->k == SX_I ? hTwo(8, (uint64_t)x->i) : hTwo(9, hName(x->k == SX_A ? name_intern_n(x->s, (size_t)x->n) : name_intern(sx_str(x))));
}
/* the declarations of the module that are hashed (by their items): one that is taken again is not written again */
static IMap hashSeen;
/* EXPOUND_LEVELS_OUT=<file> writes the level file (ndjson.h) of the modules of the list, given with "trusted":
   EXPOUND_LEVELS_FROM=<export>, EXPOUND_LEVELS_HASHES=<the export's hashes, from a run with EXPOUND_HASHES>.
   EXPOUND_LEVELS_MOVE=1: the modules are of another export, and EXPOUND_LEVELS is that one's: solved levels moved to a new export.
   Written are the declarations that the export does not have or has otherwise: one is the same if all its levels are
   written the same way, not only equal, and all else is the same up to the names of bound variables (64-bit hashes).
   The file is <file>.part until it is complete. If anything of the list cannot go into it, that is printed, no file is
   written, and the exit code is not 0 */
static FILE *levOut = NULL; static Nd *levNd; static IMap levHash, levNames, levLv, levClosed, levOpen, levVar;
static long levN, levL, levE; static int levNew = 0, levChanged = 0;
static Sx **levDecls = NULL; static int levNDecls = 0; static IMap levPos;
/* the module of the list that is read; levHave: the export has a declaration of it; levAdd: one of the level file's own */
static const char *levModule; static bool levHave, levAdd; static char *levPart = NULL; static int levLeft = 0, levMods = 0, levLate = 0;
/* a constant -> the module of the export that it is in or comes after, from 1. levDep: the last of those that a declaration
   uses, levModDep: a module's. An added module goes there: no later than it must, as others may use it */
static IMap levRank, levDone, levPar, levRead; static uint64_t levDep, levModDep;
static void levUse(int c) { uint64_t v; if (im_find(&levRank, (uint64_t)c, &v) && v > levDep) levDep = v; }
void hash_left(const char *what, const char *why) { if (!getenv("EXPOUND_LEVELS_OUT")) return; levLeft++; printf("level file: left out: %s: %s\n", what, why); }
static void jStr(const char *s, size_t n) {
  fputc('"', levOut);
  for (size_t k = 0; k < n; k++) { unsigned char c = (unsigned char)s[k]; if (c == '"' || c == '\\') fprintf(levOut, "\\%c", c); else if (c < 32) fprintf(levOut, "\\u%04x", c); else fputc(c, levOut); }
  fputc('"', levOut);
}
/* a name's number: the export's, if it has a name that prints so; else a new one, a component for each part between dots */
static long jName(const char *s, size_t n) {
  if (n == 0) return 0;
  uint64_t v; int c = name_intern_n(s, n); if (im_find(&levNames, (uint64_t)c, &v)) return (long)v;
  size_t k = n; while (k > 0 && s[k - 1] != '.') k--;
  if (k == n) k = 0;   /* a dot at the end: one component */
  long pre = k ? jName(s, k - 1) : 0; long i = ++levN;
  fprintf(levOut, "{\"in\":%ld,\"str\":{\"pre\":%ld,\"str\":", i, pre); jStr(s + k, n - k); fputs("}}\n", levOut);
  im_insert(&levNames, (uint64_t)c, (uint64_t)i); return i;
}
static long jNm(int c) { const char *s = name_str(c); return jName(s, strlen(s)); }
/* an expression's number: the export's or an earlier line's if its content is there, else the next one, and its line is to be written */
static long levSame[2], levOld[2]; static bool levImpl = false;   /* found in the export, and in this file; by levels and expressions */
static bool jMade(long *i, uint8_t kind, uint32_t a, uint32_t b, uint32_t c, const uint32_t *us) {
  bool made; *i = (long)nd_share((NdExpr){ .a = a, .b = b, .c = c, .k = kind }, us, &made);
  if (made) levE = *i; else if ((size_t)*i < levNd->nexprs) levSame[1]++; else levOld[1]++;
  return made;
}
/* the text of String.ofList of characters, as Lean writes such a term (ndString); false: it is none, or has a zero character */
static bool jText(Term *t, Str *b) {
  static int nm[5] = { -1 }; if (nm[0] < 0) { const char *const s[5] = { "String.ofList", "List.nil", "List.cons", "Char", "Char.ofNat" }; for (int k = 5; k-- > 0; ) nm[k] = name_intern(s[k]); }
#define IS(t_, k_, n_) ((t_)->kind == K_CONST && (t_)->x == nm[k_] && (t_)->u.ls->n == (n_) && ((n_) == 0 || (t_)->u.ls->l[0]->kind == L_ZERO))
  if (t->kind != K_APP || !IS(t->u.c.a, 0, 0)) return false;
  for (t = t->u.c.b; t->kind == K_APP && t->u.c.a->kind == K_APP; t = t->u.c.b) {
    Term *cons = t->u.c.a->u.c.a, *ch = t->u.c.a->u.c.b;
    if (cons->kind != K_APP || !IS(cons->u.c.a, 2, 1) || !IS(cons->u.c.b, 3, 0) || ch->kind != K_APP || !IS(ch->u.c.a, 4, 0) || ch->u.c.b->kind != K_LIT || mpz_cmp_ui(ch->u.c.b->u.n, 0x10FFFF) > 0) return false;
    unsigned long u = mpz_get_ui(ch->u.c.b->u.n); if (u == 0 || (u >= 0xD800 && u < 0xE000)) return false;
    char x[4]; int n = u < 0x80 ? 1 : u < 0x800 ? 2 : u < 0x10000 ? 3 : 4;
    for (int k = n; k-- > 1; u >>= 6) x[k] = (char)(0x80 | (u & 63));
    x[0] = (char)(n == 1 ? u : ((0xF00 >> n) & 0xFF) | u); str_addn(b, x, (size_t)n);
  }
  bool r = t->kind == K_APP && IS(t->u.c.a, 1, 1) && IS(t->u.c.b, 3, 0);
#undef IS
  if (r) { levUse(nm[0]); levUse(nm[1]); levUse(nm[2]); levUse(nm[3]); levUse(nm[4]); }
  return r;
}
static long jLevel(Level *l) {
  uint64_t v; if (l->kind == L_ZERO) return 0;
  if (im_find(&levLv, (uint64_t)l->id, &v)) return (long)v;
  long a = l->kind == L_PARAM ? jNm(l->p) : jLevel(l->a), b = l->kind == L_MAX || l->kind == L_IMAX ? jLevel(l->b) : 0; bool made;
  long i = (long)nd_shareLevel(l->kind, l->kind == L_PARAM ? (uint32_t)l->p : (uint32_t)a, (uint32_t)b, &made);
  if (made) levL = i; else levSame[0]++;
  if (!made) ;
  else if (l->kind == L_PARAM) fprintf(levOut, "{\"il\":%ld,\"param\":%ld}\n", i, a);
  else if (l->kind == L_SUCC) fprintf(levOut, "{\"il\":%ld,\"succ\":%ld}\n", i, a);
  else fprintf(levOut, "{\"il\":%ld,\"%s\":[%ld,%ld]}\n", i, l->kind == L_MAX ? "max" : "imax", a, b);
  im_insert(&levLv, (uint64_t)l->id, (uint64_t)i); return i;
}
static long jVar(int32_t x) { uint64_t v; if (!im_find(&levVar, (uint64_t)(uint32_t)x, &v) || v == EXP_ABSENT) raise_fail("level file: a free variable"); return (long)v; }
static long jTerm(Term *t, long depth) {
  uint64_t v, key = 0; bool closed = fvs_len(t->fvs) == 0; long a, b, c, i;
  if (closed) { if (im_find(&levClosed, (uint64_t)t->id, &v)) return (long)v; }
  else {
    key = expMix(0x51ed270b, t->id); for (int k = 0; k < t->fvs->n; k++) key = expMix(key, (uint64_t)(depth - jVar(t->fvs->v[k])));
    if (im_find(&levOpen, key, &v)) return (long)v;
  }
  switch (t->kind) {
    case K_SORT: a = jLevel(t->u.l); if (jMade(&i, NE_SORT, (uint32_t)a, 0, 0, NULL)) fprintf(levOut, "{\"ie\":%ld,\"sort\":%ld}\n", i, a); break;
    case K_CONST: {
      int n = t->u.ls->n; uint32_t *ls = xmalloc((size_t)(n ? n : 1) * sizeof(uint32_t)); levUse(t->x);
      for (int k = 0; k < n; k++) ls[k] = (uint32_t)jLevel(t->u.ls->l[k]);
      if (!jMade(&i, NE_CONST, (uint32_t)t->x, 0, (uint32_t)n, ls)) { free(ls); break; }
      a = jNm(t->x); fprintf(levOut, "{\"ie\":%ld,\"const\":{\"name\":%ld,\"us\":[", i, a);
      for (int k = 0; k < n; k++) fprintf(levOut, k ? ",%u" : "%u", ls[k]);
      fputs("]}}\n", levOut); free(ls); break;
    }
    case K_VAR: a = depth - 1 - jVar(t->x); if (jMade(&i, NE_BVAR, (uint32_t)a, 0, 0, NULL)) fprintf(levOut, "{\"ie\":%ld,\"bvar\":%ld}\n", i, a); break;
    case K_APP: {
      Str s; str_init(&s);
      if (closed && jText(t, &s)) {
        if (jMade(&i, NE_STR, (uint32_t)name_intern_n(s.s ? s.s : "", s.n), 0, 0, NULL)) { fprintf(levOut, "{\"ie\":%ld,\"strVal\":", i); jStr(s.s, s.n); fputs("}\n", levOut); }
        str_free(&s); break;
      }
      str_free(&s); a = jTerm(t->u.c.a, depth); b = jTerm(t->u.c.b, depth);
      if (jMade(&i, NE_APP, (uint32_t)a, (uint32_t)b, 0, NULL)) fprintf(levOut, "{\"ie\":%ld,\"app\":{\"fn\":%ld,\"arg\":%ld}}\n", i, a, b);
      break;
    }
    case K_LAM: case K_PI: case K_LET: {
      Term *x = t->u.c.a; a = jTerm(varTy(x), depth); c = t->kind == K_LET ? jTerm(varVal(x), depth) : 0;
      uint64_t old; bool had = im_find(&levVar, (uint64_t)(uint32_t)varId(x), &old);
      im_update(&levVar, (uint64_t)(uint32_t)varId(x), (uint64_t)depth);
      b = jTerm(t->u.c.b, depth + 1);
      im_update(&levVar, (uint64_t)(uint32_t)varId(x), had ? old : EXP_ABSENT);
      if (!(t->kind == K_LET ? jMade(&i, NE_LET, (uint32_t)a, (uint32_t)c, (uint32_t)b, NULL) : jMade(&i, t->kind == K_LAM ? NE_LAM : NE_PI, (uint32_t)a, (uint32_t)b, 0, NULL))) break;
      if (t->kind == K_LET) fprintf(levOut, "{\"ie\":%ld,\"letE\":{\"name\":0,\"type\":%ld,\"value\":%ld,\"body\":%ld,\"nondep\":false}}\n", i, a, c, b);
      else fprintf(levOut, "{\"ie\":%ld,\"%s\":{\"name\":0,\"type\":%ld,\"body\":%ld,\"binderInfo\":\"default\"}}\n", i, t->kind == K_LAM ? "lam" : "forallE", a, b);
      break;
    }
    case K_LIT: {
      char *z = mpz_get_str(NULL, 10, t->u.n); if (jMade(&i, NE_NAT, (uint32_t)name_intern(z), 0, 0, NULL)) fprintf(levOut, "{\"ie\":%ld,\"natVal\":\"%s\"}\n", i, z);
      free(z); break;
    }
    case K_PROJ: a = jTerm(t->u.pj.e, depth); levUse(t->u.pj.s); if (!jMade(&i, NE_PROJ, (uint32_t)t->u.pj.s, (uint32_t)t->x, (uint32_t)a, NULL)) break; b = jNm(t->u.pj.s); fprintf(levOut, "{\"ie\":%ld,\"proj\":{\"typeName\":%ld,\"idx\":%d,\"struct\":%ld}}\n", i, b, t->x, a); break;
    default: raise_fail("level file: term");
  }
  im_insert(closed ? &levClosed : &levOpen, closed ? (uint64_t)t->id : key, (uint64_t)i); return i;
}
static long jSxName(Sx *x) { const char *s = x->k == SX_A ? name_str(name_intern_n(x->s, (size_t)x->n)) : sx_str(x); return jName(s, strlen(s)); }
static void levelsDecl(DeclCtx *c, Term *ty, Term *val, uint64_t t, uint64_t v, uint64_t h) {
  uint64_t o; int id = name_intern(c->name); bool had = im_find(&levHash, (uint64_t)id, &o); im_update(&levRead, (uint64_t)id, 1);
  if (had && o == hTwo(hTwo(hTwo(t, v), h), hName(name_intern(c->kind)))) return;
  if (im_find(&levDone, (uint64_t)id, NULL)) { hash_left(c->name, "it is declared twice"); return; }
  levDep = 0;
  Sx **l = c->l; im_clear(&levClosed); im_clear(&levOpen); im_clear(&levVar);
  long a = jTerm(ty, 0), b = 0; if (val) { cfg.inProof = true; b = jTerm(val, 0); cfg.inProof = false; }
  bool ind = strcmp(c->kind, "ind") == 0, ctor = strcmp(c->kind, "ctor") == 0, rec = strcmp(c->kind, "rec") == 0;
  long rs[256][2], name = jNm(id), *ps = xmalloc((size_t)(c->nlps + 1) * sizeof(long)), in = ctor ? jSxName(l[4]) : 0; int nr = 0;
  for (int k = 0; k < c->nlps; k++) ps[k] = jNm(c->lps[k]);
  if (rec) for (int k = 0; k < l[9]->n; k++, nr++) {
    if (nr == 256) raise_fail("level file: a recursor with more than 256 rules");
    im_clear(&levClosed); im_clear(&levOpen); im_clear(&levVar);
    cfg.inProof = true; rs[nr][0] = jSxName(l[9]->l[k]->l[0]); rs[nr][1] = jTerm(conv(c->f, (int)l[9]->l[k]->l[2]->i, NULL), 0); cfg.inProof = false;
  }
  long cs[256]; if (ind) { if (l[6]->n > 256) raise_fail("level file: a type with more than 256 constructors"); for (int k = 0; k < l[6]->n; k++) cs[k] = jSxName(l[6]->l[k]); }
  /* a new one: before the next declaration of the module that the export has, or after the last one */
  long at = 0; const char *where = NULL; uint64_t p0, own = 0;
  if (had) im_find(&levRank, (uint64_t)id, &own);
  if (!had && levHave && im_find(&levPos, (uint64_t)id, &p0)) {
    for (int k = (int)p0 + 1; k < levNDecls && !where; k++) if (im_find(&levHash, (uint64_t)name_intern(sx_str(levDecls[k]->l[1])), NULL)) { where = "before"; at = jSxName(levDecls[k]->l[1]); im_find(&levRank, (uint64_t)name_intern(sx_str(levDecls[k]->l[1])), &own); }
    for (int k = (int)p0 - 1; k >= 0 && !where; k--) if (im_find(&levHash, (uint64_t)name_intern(sx_str(levDecls[k]->l[1])), NULL)) { where = "after"; at = jSxName(levDecls[k]->l[1]); im_find(&levRank, (uint64_t)name_intern(sx_str(levDecls[k]->l[1])), &own); }
  }
  if (ctor) levUse(name_intern(sx_str(l[4])));
  if (rec) for (int k = 0; k < nr; k++) levUse(name_intern(sx_str(l[9]->l[k]->l[0])));
  if (own && levDep > own && levLate++ < 5) printf("level file: %s uses a declaration of a later module, %s\n", c->name, levNd->mods[levDep - 1].name);
  if (!had && own) im_update(&levRank, (uint64_t)id, own);
  if (levDep > levModDep) levModDep = levDep;
  fputc('{', levOut); if (!had && !where) { fputs("\"of\":", levOut); jStr(levModule, strlen(levModule)); fputc(',', levOut); } if (where) fprintf(levOut, "\"%s\":%ld,", where, at);
  if (ind || ctor || rec) fprintf(levOut, "\"inductive\":{%s\"%s\":[", ind ? "\"ctors\":[],\"recs\":[]," : ctor ? "\"types\":[],\"recs\":[]," : "\"types\":[],\"ctors\":[],", ind ? "types" : ctor ? "ctors" : "recs");
  else fprintf(levOut, "\"%s\":", c->kind);
  fprintf(levOut, "{\"name\":%ld,\"levelParams\":[", name); for (int k = 0; k < c->nlps; k++) fprintf(levOut, k ? ",%ld" : "%ld", ps[k]);
  fprintf(levOut, "],\"type\":%ld", a); if (val) fprintf(levOut, ",\"value\":%ld", b);
#define I(k) ((long)l[k]->i)
  if (strcmp(c->kind, "def") == 0) { if (l[5]->k == SX_I) fprintf(levOut, ",\"hints\":{\"regular\":%ld}", I(5)); else fprintf(levOut, ",\"hints\":\"%s\"", isA(l[5], "abbrev") ? "abbrev" : "opaque"); }
  if (ind) { fprintf(levOut, ",\"numParams\":%ld,\"numIndices\":%ld,\"isRec\":%s,\"ctors\":[", I(4), I(5), I(7) ? "true" : "false"); for (int k = 0; k < l[6]->n; k++) fprintf(levOut, k ? ",%ld" : "%ld", cs[k]); fputc(']', levOut); }
  if (ctor) fprintf(levOut, ",\"induct\":%ld,\"numParams\":%ld,\"numFields\":%ld", in, I(5), I(6));
  if (rec) {
    fprintf(levOut, ",\"numParams\":%ld,\"numIndices\":%ld,\"numMotives\":%ld,\"numMinors\":%ld,\"k\":%s,\"rules\":[", I(4), I(5), I(6), I(7), I(8) ? "true" : "false");
    for (int k = 0; k < nr; k++) fprintf(levOut, "%s{\"ctor\":%ld,\"nfields\":%ld,\"rhs\":%ld}", k ? "," : "", rs[k][0], (long)l[9]->l[k]->l[1]->i, rs[k][1]);
    fputc(']', levOut);
  }
#undef I
  fputs(ind || ctor || rec ? "}]}}\n" : "}}\n", levOut); free(ps);
  if (had) levChanged++; else levNew++;
  im_insert(&levDone, (uint64_t)id, 1); im_update(&levPar, (uint64_t)id, (uint64_t)c->nlps + 1);
}
static void levelsOpen(void) {
  const char *out = getenv("EXPOUND_LEVELS_OUT"), *from = getenv("EXPOUND_LEVELS_FROM"), *hs = getenv("EXPOUND_LEVELS_HASHES");
  if (!out) return;
  if (!from || !hs) raise_fail("EXPOUND_LEVELS_OUT needs EXPOUND_LEVELS_FROM and EXPOUND_LEVELS_HASHES");
  nd_shaOn(); levNd = getenv("EXPOUND_LEVELS_MOVE") ? nd_openAlone(from) : nd_plain(nd_open(from)); FILE *in = fopen(hs, "rb"); if (!in) raise_fail("cannot read EXPOUND_LEVELS_HASHES");
  IMap *ms[] = { &levHash, &levNames, &levLv, &levClosed, &levOpen, &levVar, &levPos, &levRank, &levDone, &levPar, &levRead }; for (int k = 0; k < 11; k++) im_init(ms[k], 1024);
  size_t cap = 1 << 16; char *b = xmalloc(cap); bool said = false;
  while (fgets(b, (int)cap, in)) {
    char *x[5]; int n = 0; for (char *q = b; n < 5; q++) { x[n++] = q; q = strchr(q, '\t'); if (!q) break; *q = 0; }
    if (n != 5) raise_fail("EXPOUND_LEVELS_HASHES: not a file of EXPOUND_HASHES");
    if (strcmp(x[0], "export") == 0) {
      if (said || strncmp(x[2], "sha256:", 7) != 0 || strcmp(x[2] + 7, levNd->sha) != 0) { char m[1400]; snprintf(m, sizeof m, "EXPOUND_LEVELS_HASHES was made from another export (%.500s, %.80s) than %.500s (sha256:%s)", x[1], x[2], levNd->path, levNd->sha); raise_fail(m); }
      if (strstr(x[4], "levels=1")) raise_fail("EXPOUND_LEVELS_HASHES was made from the export with a level file, not from the export alone");
      if ((strstr(x[4], "beta=1") != NULL) != hashBeta) raise_fail("EXPOUND_LEVELS_HASHES was made with another EXPOUND_HASHES_BETA");
      levImpl = strstr(x[3], "implementations=1") != NULL; said = true; continue;
    }
    im_update(&levHash, (uint64_t)name_intern(x[1]), hTwo(hTwo(hTwo(strtoull(x[2], NULL, 16), strtoull(x[3], NULL, 16)), strtoull(x[4], NULL, 16)), hName(name_intern(x[0]))));
  }
  free(b); fclose(in);
  if (!said) raise_fail("EXPOUND_LEVELS_HASHES does not say which export it was made from: make it again, with EXPOUND_HASHES in a run that ends");
  /* names of declarations first: a name that only prints so is another name */
  for (int k = 0; k < levNd->ndecls; k++) { int c = nd_constName(levNd, levNd->decls[k].name); if (!im_find(&levNames, (uint64_t)c, NULL)) im_insert(&levNames, (uint64_t)c, levNd->decls[k].name); }
  for (size_t k = 1; k < levNd->nnames; k++) { int c = nd_name(levNd, (uint32_t)k); if (!im_find(&levNames, (uint64_t)c, NULL)) im_insert(&levNames, (uint64_t)c, k); }
  if (levNd->nameIds.direct != levNd->nnames || levNd->levelIds.direct != levNd->nlevels || levNd->exprIds.direct != levNd->nexprs) raise_fail("the export's numbers are not consecutive: no level file can go with it");
  /* Impl.x is read as x: the place of x, if the export has both */
  for (int s = 0; s < 2; s++) for (int m = 0; m < levNd->nmods; m++) for (int k = 0; k < levNd->mods[m].n; k++) {
    int c = nd_constName(levNd, levNd->decls[levNd->mods[m].decls[k]].name), o = s ? nd_implName(c) : c;
    if (!im_find(&levRank, (uint64_t)o, NULL)) im_insert(&levRank, (uint64_t)o, (uint64_t)m + 1);
  }
  levN = (long)levNd->nnames - 1; levL = (long)levNd->nlevels - 1; levE = (long)levNd->nexprs - 1;
  levPart = xmalloc(strlen(out) + 6); strcpy(levPart, out); strcat(levPart, ".part");
  levOut = fopen(levPart, "wb"); if (!levOut) raise_fail("cannot write EXPOUND_LEVELS_OUT");
  fprintf(levOut, "{\"levels\":{\"format\":2,\"export\":\"sha256:%s\",\"in\":%ld,\"il\":%ld,\"ie\":%ld%s,\"rule\":{\"name\":\"%s\",\"version\":%d}}}\n", levNd->sha, levN, levL, levE, levImpl ? ",\"implementations\":true" : "", mode_get()->rule, mode_get()->version);
  nd_shareInit(levNd, levImpl);
}
static void levelsModule(Sx **decls, int n, const char *modName) {
  im_clear(&hashSeen);
  if (!levOut) return;
  levModule = modName; levHave = levAdd = false; levModDep = 0;
  levDecls = decls; levNDecls = n; im_clear(&levPos);
  for (int k = 0; k < n; k++) {
    if (decls[k]->n < 2) continue;
    int c = name_intern(sx_str(decls[k]->l[1])); im_update(&levPos, (uint64_t)c, (uint64_t)k);
    if (im_find(&levHash, (uint64_t)c, NULL)) levHave = true;
  }
  levAdd = !levHave; for (int k = 0; k < levNd->nmods && levAdd; k++) if (strcmp(levNd->mods[k].name, modName) == 0) levAdd = false;
}
/* after a module's declarations: the line of an added one */
static void levelsModuleEnd(Sx **decls, int n) {
  if (!levOut || !levAdd || n == 0) return;
  const char *after = levModDep ? levNd->mods[levModDep - 1].name : ""; bool any = false;
  for (int k = 0; k < n; k++) if (decls[k]->n >= 2) {
    int c = name_intern(sx_str(decls[k]->l[1])); if (!im_find(&levDone, (uint64_t)c, NULL)) continue;
    any = true; if (levModDep) im_update(&levRank, (uint64_t)c, levModDep);
  }
  if (!any) return;
  fputs("{\"module\":", levOut); jStr(levModule, strlen(levModule)); fputs(",\"after\":", levOut); jStr(after, strlen(after)); fputs("}\n", levOut); levMods++;
}
static void hashDecl(DeclCtx *c) {
  if (im_find(&hashSeen, (uint64_t)(uintptr_t)c->sx, NULL)) return;
  Sx **l = c->l; bool val = strcmp(c->kind, "def") == 0 || strcmp(c->kind, "thm") == 0 || strcmp(c->kind, "opaque") == 0, rec = strcmp(c->kind, "rec") == 0;
  HCtx x; im_init(&x.depth, 256); im_init(&x.memo, 1024); x.n = 0;
  Term *ty = conv(c->f, (int)l[3]->i, NULL), *vl = NULL;
  uint64_t t = hTerm(&x, ty), v = 0, h = hSx(l[2]);
  if (val) { cfg.inProof = true; vl = conv(c->f, (int)l[4]->i, NULL); v = hTerm(&x, vl); cfg.inProof = false; }
  for (int k = val ? 5 : 4; k < c->n; k++) {
    if (rec && k == 9) for (int q = 0; q < l[9]->n; q++) { Sx **r = l[9]->l[q]->l; h = hTwo(hTwo(h, hSx(r[0])), hSx(r[1])); cfg.inProof = true; h = hTwo(h, hTerm(&x, conv(c->f, (int)r[2]->i, NULL))); cfg.inProof = false; }
    else h = hTwo(h, hSx(l[k]));
  }
  im_free(&x.depth); im_free(&x.memo);
  if (levOut) levelsDecl(c, ty, vl, t, v, h);
  if (hashOut) fprintf(hashOut, "%s\t%s\t%016llx\t%016llx\t%016llx\n", c->kind, c->name, (unsigned long long)t, (unsigned long long)v, (unsigned long long)h);
  im_insert(&hashSeen, (uint64_t)(uintptr_t)c->sx, 1);
}
/* the line "without" (ndjson.h) */
static int levelsWithout(void) {
  int n, given = 0, w = 0; uint8_t *no = nd_misfits(levNd, levImpl, &levPar, &n); if (!n) { free(no); return 0; }
  long *v = xmalloc((size_t)n * sizeof(long));
  for (int m = 0; m < levNd->nmods; m++) for (int q = 0; q < levNd->mods[m].n; q++) {
    int k = levNd->mods[m].decls[q]; if (!no[k]) continue;
    int c = nd_constName(levNd, levNd->decls[k].name); if (levImpl) c = nd_implName(c);
    no[k] = 0; v[w++] = jNm(c); if (im_find(&levRead, (uint64_t)c, NULL) && given++ < 5) printf("level file: %s is in the modules as in the export, but what it uses has other levels\n", name_str(c));
  }
  fputs("{\"without\":[", levOut); for (int k = 0; k < w; k++) fprintf(levOut, k ? ",%ld" : "%ld", v[k]); fputs("]}\n", levOut);
  free(v); free(no); return w;
}
static bool hashing(void) { static int on = -1; if (on < 0) { const char *p = getenv("EXPOUND_HASHES"); hashOut = p ? fopen(p, "wb") : NULL; hashBeta = getenv("EXPOUND_HASHES_BETA") != NULL; im_init(&hashSeen, 1024); on = hashOut != NULL; levelsOpen(); on = hashOut || levOut; } return on; }
/* complete: every module of the list was read. false: a level file was asked for and is not written */
bool hash_close(bool complete) {
  const char *out = getenv("EXPOUND_LEVELS_OUT");
  if (hashOut) {
    if (complete) for (Nd *d = nd_first(); d; d = d->next) if (d->hashed)
      fprintf(hashOut, "export\t%s\tsha256:%s\timplementations=%d\tbeta=%d levels=%d\n", d->path, d->sha, getenv("EXPOUND_IMPLEMENTATIONS") != NULL, hashBeta, getenv("EXPOUND_LEVELS") != NULL);
    fclose(hashOut);
  }
  if (!out) return true;
  if (!complete) hash_left("the rest of the list", "the run ended before it");
  if (!levOut) { printf("level file: nothing of the list could be read for it; %s is not written\n", out); return false; }
  int without = levLeft ? 0 : levelsWithout(); bool ok = !ferror(levOut); if (fclose(levOut) != 0) ok = false;
  levOut = NULL;
  if (levLeft) printf("level file: not complete, %d left out; %s is not written\n", levLeft, out);
  else if (!ok || (remove(out), rename(levPart, out) != 0)) { printf("level file: cannot write %s\n", out); ok = false; }
  if (levLeft || !ok) { remove(levPart); return false; }
  printf("level file: %d declarations of the export replaced, %d new, %d modules added\n", levChanged, levNew, levMods);
  if (without) printf("level file: %d declarations of the export left out, they do not fit these levels\n", without);
  printf("level file: %ld names, %ld levels, %ld expressions new; of the export's %zu levels, %zu expressions (%zu and %zu different ones) taken %ld and %ld times\n", levN - (long)levNd->nnames + 1,
         levL - (long)levNd->nlevels + 1, levE - (long)levNd->nexprs + 1, levNd->nlevels - 1, levNd->nexprs, nd_shareLevels, nd_shareExprs, levSame[0], levSame[1]);
  if (getenv("EXPOUND_MEMDEBUG")) printf("level file: %ld times an expression of an earlier declaration\n", levOld[1]);
  if (levLate) printf("level file: %d declarations use one of a later module\n", levLate);
  return true;
}

/* the body of a declaration: its outcome (exceptions pass through) */
static OutKind body(DeclCtx *c) {
  File *f = c->f; Sx **l = c->l;
  if (c->done) {
    /* reuse: added as it is, unchecked */
    /* SML: add (name, lps, convType f tyi, info ()): the value after the type. The type is not
       inferred again (it was when the declaration was checked): over a long chain of trusted
       modules that inference was most of the run's time and its nodes most of its memory.
       EXPOUND_DONE_TYPES=1 infers it as before */
    static int inferDone = -1; if (inferDone < 0) inferDone = getenv("EXPOUND_DONE_TYPES") ? 1 : 0;
    Term *t = inferDone ? convType(f, (int)l[3]->i) : conv(f, (int)l[3]->i, NULL);
    CDecl *d;
    if (strcmp(c->kind, "def") == 0) { d = newDecl(C_DEF); d->value = conv(f, (int)l[4]->i, NULL); d->height = hintHeight(l[5]); }
    else d = newDecl(strcmp(c->kind, "thm") == 0 ? C_THM : C_OPQ);
    add(c->name, c->lps, c->nlps, t, d);
    derivation_skipped++;
    return O_OK;
  }
  if (strcmp(c->kind, "axiom") == 0) {
    Term *t = convType(f, (int)l[3]->i);
    add(c->name, c->lps, c->nlps, t, newDecl(C_AX));
    derivationStatement(c->name, "axiom", c->lps, c->nlps, t);
    return O_OK;
  }
  if (strcmp(c->kind, "def") == 0) {
    Term *t = convType(f, (int)l[3]->i);
    Term *value = conv(f, (int)l[4]->i, NULL);
    if (subtypeT(tyOf(value), t)) {
      { extern void wrap_def(const char *, int *, int, Term *); wrap_def(c->name, c->lps, c->nlps, value); }
      derivationValue(c->name, "def", c->lps, c->nlps, t, value);
      CDecl *d = newDecl(C_DEF); d->value = value; d->height = hintHeight(l[5]);
      add(c->name, c->lps, c->nlps, t, d);
      return O_OK;
    }
    add(c->name, c->lps, c->nlps, t, newDecl(C_AX));
    free(g_exmsg); g_exmsg = xstrdup("value does not have the declared type");
    return O_FAILED;
  }
  if (strcmp(c->kind, "thm") == 0) {
    int tyi = (int)l[3]->i, vi = (int)l[4]->i;
    Handler h; volatile OutKind res = O_OK;
    if (TRY(h)) {
      Term *t = convType(f, tyi);
      if (!lv_isZeroL(sortOf(tyOf(t)))) {
        add(c->name, c->lps, c->nlps, t, newDecl(C_THM));
        free(g_exmsg); g_exmsg = xstrdup("theorem statement is not a proposition"); res = O_FAILED;
      } else if (cfg.skipProofs) { add(c->name, c->lps, c->nlps, t, newDecl(C_THM)); res = O_NOPROOF; }
      else {
        { int u = firstUnknown(f, vi); if (u >= 0) raise_unknown(u); }
        add(c->name, c->lps, c->nlps, t, newDecl(C_THM));
        Expr *e = exprAt(f, vi);
        if (e->r != RS && par_threads() > 1 && !g_worker && strncmp(c->name, "ImplAux.", 8) != 0) {
          queueProof(c->name, c->lps, c->nlps, t, vi); res = O_QUEUED;
        } else if (e->r == RS) {
          if (lv_isZero(levelAt(f, e->a))) res = O_NOPROOF;
          else { free(g_exmsg); g_exmsg = xstrdup("proof does not prove the statement"); res = O_FAILED; }
        } else {
          cfg.inProof = true; tc_proofSeq = lookup(name_intern(c->name))->seq;
          Handler h2; bool okp = false;
          if (TRY(h2)) {
            Term *value = conv(f, vi, NULL);
            okp = subtypeT(tyOf(value), t);
            if (okp) derivationValue(c->name, "thm", c->lps, c->nlps, t, value);
            try_pop(&h2);
          } else { cfg.inProof = false; tc_proofSeq = 0; rethrow(); }
          cfg.inProof = false; tc_proofSeq = 0;
          if (okp) res = O_OK;
          else { free(g_exmsg); g_exmsg = xstrdup("proof does not prove the statement"); res = O_FAILED; }
        }
      }
      try_pop(&h);
    } else {
      if (g_ex == EX_TYPE || g_ex == EX_TIMEOUT) {
        int ex = g_ex; char *msg = g_exmsg ? xstrdup(g_exmsg) : NULL;
        addAnyway(f, c->name, c->lps, c->nlps, tyi, newDecl(C_THM));
        free(g_exmsg); g_exmsg = msg; throw_ex(ex);
      }
      rethrow();
    }
    return res;
  }
  if (strcmp(c->kind, "opaque") == 0) {
    Term *t = convType(f, (int)l[3]->i);
    Term *value = conv(f, (int)l[4]->i, NULL);
    add(c->name, c->lps, c->nlps, t, newDecl(C_OPQ));
    if (subtypeT(tyOf(value), t)) { derivationValue(c->name, "opaque", c->lps, c->nlps, t, value); return O_OK; }
    free(g_exmsg); g_exmsg = xstrdup("value does not have the declared type");
    return O_FAILED;
  }
  if (strcmp(c->kind, "quot") == 0) {
    int k = strcmp(c->name, "Quot") == 0 ? 0 : strcmp(c->name, "Quot.mk") == 0 ? 1 : strcmp(c->name, "Quot.lift") == 0 ? 2 : 3;
    if (k == 3 && strcmp(c->name, "Quot.ind") != 0) err("not a constant of the quotient");
    Term *t = convType(f, (int)l[3]->i);
    checkQuot(k, t, c->lps, c->nlps);
    CDecl *d = newDecl(C_QUOT); d->quot = k;
    add(c->name, c->lps, c->nlps, t, d);
    derivationStatement(c->name, "quot", c->lps, c->nlps, t);
    return O_TRUSTED;
  }
  if (strcmp(c->kind, "ind") == 0) {
    int np = (int)l[4]->i, ni = (int)l[5]->i;
    Term *t = convType(f, (int)l[3]->i);
    Level *level = resultLevel(t, np + ni);
    CDecl *d = newDecl(C_IND); d->np = np; d->ni = ni; d->level = level; d->isRec = l[7]->i == 1;
    d->nctors = l[6]->n; d->ctors = palloc((d->nctors ? d->nctors : 1) * sizeof(int));
    for (int k = 0; k < d->nctors; k++) d->ctors[k] = name_intern(sx_str(l[6]->l[k]));
    add(c->name, c->lps, c->nlps, t, d);
    /* block := !block @ [name] (a fresh list: the old one may be a group's) */
    IList *nb = palloc(sizeof(IList)); nb->n = (block ? block->n : 0) + 1; nb->v = palloc(nb->n * sizeof(int));
    for (int k = 0; k + 1 < nb->n; k++) nb->v[k] = block->v[k];
    nb->v[nb->n - 1] = name_intern(c->name); block = nb;
    derivationStatement(c->name, "ind", c->lps, c->nlps, t); derivationStruct(c->name, d);
    return O_OK;
  }
  if (strcmp(c->kind, "ctor") == 0) {
    Term *t = convType(f, (int)l[3]->i);
    CDecl *d = newDecl(C_CTOR); d->ind = name_intern(sx_str(l[4])); d->np = (int)l[5]->i; d->nf = (int)l[6]->i;
    add(c->name, c->lps, c->nlps, t, d);
    checkCtor(t, d->ind, d->np, d->nf);
    derivationStatement(c->name, "ctor", c->lps, c->nlps, t); derivationStruct(c->name, d);
    return O_OK;
  }
  if (strcmp(c->kind, "rec") == 0) {
    Term *t = convType(f, (int)l[3]->i);
    int np = (int)l[4]->i, ni = (int)l[5]->i, nmot = (int)l[6]->i, nmin = (int)l[7]->i; bool k = l[8]->i == 1;
    CDecl *d0 = newDecl(C_REC); d0->lps = c->lps; d0->nlps = c->nlps; d0->ty = t;
    d0->np = np; d0->ni = ni; d0->nmot = nmot; d0->nmin = nmin; d0->k = k;
    addDecl(name_intern(c->name), d0);
    Sx *rs = l[9]; int nr = rs->n;
    Rule *rules = palloc((nr ? nr : 1) * sizeof(Rule));
    for (int q = 0; q < nr; q++) {
      Sx *r = rs->l[q];
      if (r->k != SX_L || r->n != 3 || r->l[1]->k != SX_I || r->l[2]->k != SX_I) raise_fail("rule");
      rules[q].ctor = name_intern(sx_str(r->l[0])); rules[q].nf = (int)r->l[1]->i;
      rules[q].rhs = conv(f, (int)r->l[2]->i, NULL);
    }
    int ind = -1;
    if (nr > 0) { CDecl *cd = lookup(rules[0].ctor); if (cd && cd->kind == C_CTOR) ind = cd->ind; }
    CDecl *d = newDecl(C_REC); d->np = np; d->ni = ni; d->nmot = nmot; d->nmin = nmin; d->k = k;
    d->rules = rules; d->nrules = nr; d->recInd = ind;
    add(c->name, c->lps, c->nlps, t, d);
    Handler h;
    if (TRY(h)) {
      cfg.inProof = true;
      Handler h2;
      if (TRY(h2)) {
        IList *blk = recBlock(c->name);
        checkRec(blk->v, blk->n, name_intern(c->name), c->lps, c->nlps, t, np, ni, nmot, nmin, k, rules, nr);
        try_pop(&h2);
      } else { cfg.inProof = false; rethrow(); }
      cfg.inProof = false;
      dropProofTier(f);
      try_pop(&h);
    } else { dropProofTier(f); rethrow(); }
    derivationStatement(c->name, "rec", c->lps, c->nlps, t); derivationStruct(c->name, d);
    return O_OK;
  }
  return O_OK;
}

extern TLS bool tc_implDecl;
static OutKind attempt(DeclCtx *c, const int64_t *idxs, int nidx) {
  Handler h; volatile OutKind r;
  if (TRY(h)) {
    checkLps(c->f, c->lps, c->nlps, idxs, nidx);
    if (implNd) { int id = name_intern(c->name); NdDecl *x = nd_decl(implNd, "", id); plainProj = x && nd_projFnOf(implNd, id); }
    bool hash = hashing() && g_trustModule, rec = strcmp(c->kind, "rec") == 0;   /* a recursor's rules name it */
    if (rec) r = body(c);
    if (hash) {
      /* a constant that comes later in the module: the declaration is taken again after it */
      Handler hh; if (TRY(hh)) { hashDecl(c); try_pop(&hh); } else { cfg.inProof = false; if (!rec || g_ex != EX_UNKNOWN) rethrow(); if (hashOut) fprintf(hashOut, "rec\t%s\t-\t-\t-\n", c->name); }
    }
    if (!rec) r = body(c);
    try_pop(&h);
  } else {
    switch (g_ex) {
      case EX_UNKNOWN: r = O_DEFERRED; break;
      case EX_TYPE: r = O_FAILED; break;
      case EX_TIMEOUT: r = O_TIMEDOUT; break;
      case EX_SUBSCRIPT: free(g_exmsg); g_exmsg = xstrdup("subscript (malformed input?)"); r = O_FAILED; break;
      default: rethrow();
    }
  }
  return r;
}

static void decl(File *f, const char *modName, Sx *sx);
static void report(const char *name, OutKind out, const char *msg, double dt);
static void run(File *f, const char *modName, DeclCtx *c, const int64_t *idxs, int nidx) {
  if (hashLate) { hashDecl(c); return; }
  double t0 = now_sec();
  g_deadline = t0 + cfg.declTime; g_has_deadline = true;
  cfg.declNodes = 0; tc_declReset(); tc_implDecl = strncmp(c->name, "Impl.", 5) == 0 || strncmp(c->name, "ImplAux.", 8) == 0;
  stage_setSelf(stageOf(c->name));
  OutKind out = attempt(c, idxs, nidx);
  if (out == O_QUEUED) { stage_setSelf(-1); g_has_deadline = false; return; }
  if (out == O_FAILED) {
    char *m = xstrdup(g_exmsg ? g_exmsg : "");
    if (derivation_refused(m)) derivation_forgetFacts();
    clearEnvCaches(); clearTemp(); clearCaches(); forgetTemp(f);
    g_deadline = now_sec() + cfg.declTime; cfg.declNodes = 0; tc_declReset();
    OutKind o2 = attempt(c, idxs, nidx);
    if (o2 == O_OK) {
      cfg.retried++;
      printf("    %s: failed, then checked after the caches were dropped: %.300s\n", c->name, m);
      out = O_OK;
    } else { cfg.retryFail++; out = o2; }
    free(m);
  }
  stage_setSelf(-1);
  double dt = now_sec() - t0;
  g_has_deadline = false;
  if (out == O_DEFERRED) {
    if (npending == cappending) { cappending = cappending ? 2 * cappending : 64; pending = xrealloc(pending, cappending * sizeof(Pending)); }
    pending[npending].c = g_exconst; pending[npending].name = xstrdup(c->name); pending[npending].sx = c->sx; npending++;
    return;
  }
  const char *msg = out == O_FAILED ? (g_exmsg ? g_exmsg : "") : NULL;
  report(c->name, out, msg, dt);
}
static void report(const char *name, OutKind out, const char *msg, double dt) {
  addResult(name, out, msg, dt);
  if ((out == O_OK || out == O_TRUSTED || out == O_NOPROOF) && strncmp(name, "ImplAux.Iota.", 13) == 0)
    tc_addEqRule(name_intern(name));
  if (cfg.verbose || !(out == O_OK || out == O_TRUSTED || out == O_NOPROOF) || dt > 2.0) {
    printf("    %s: ", name);
    switch (out) {
      case O_OK: printf("ok"); break;
      case O_TRUSTED: printf("trusted"); break;
      case O_NOPROOF: printf("statement only"); break;
      case O_TIMEDOUT: printf("TIMEOUT"); break;
      case O_FAILED: printf("FAIL %s", msg); break;
      default: break;
    }
    printf(" (%.2f s)\n", dt);
    fflush(stdout);
  }
}

/* a queued proof checked (by a worker, or by the main thread again) */
static void proofCheck(File *f, PJob *j) {
  double t0 = now_sec();
  /* the larger limits for this proof only: cfg is the worker's for its batch */
  long nodeLimit0 = cfg.nodeLimit;
  bool more = j->retry && cfg.againNodeLimit > 0;
  if (more) cfg.nodeLimit = cfg.againNodeLimit;
  g_deadline = t0 + (more ? cfg.againTime : cfg.declTime); g_has_deadline = true; cfg.declNodes = 0; tc_declReset(); tc_implDecl = strncmp(j->name, "Impl.", 5) == 0 || strncmp(j->name, "ImplAux.", 8) == 0;
  free(j->msg); j->msg = NULL; j->fatal = false;
  stage_setSelf(stageOf(j->name));
  { CDecl *self = lookup(name_intern(j->name)); tc_proofSeq = self ? self->seq : 0; }
  Handler h;
  if (TRY(h)) {
    cfg.inProof = true;
    Term *value = conv(f, j->vi, NULL);
    bool okp = subtypeT(tyOf(value), j->t);
    if (okp) derivationValue(j->name, "thm", j->lps, j->nlps, j->t, value);
    cfg.inProof = false;
    try_pop(&h);
    j->out = okp ? O_OK : O_FAILED;
    if (!okp) j->msg = xstrdup("proof does not prove the statement");
  } else {
    cfg.inProof = false;
    j->ex = g_ex;
    switch (g_ex) {
      case EX_UNKNOWN: { char m[4096]; snprintf(m, sizeof m, "unknown constant %s", name_str(g_exconst)); j->out = O_FAILED; j->msg = xstrdup(m); break; }
      case EX_TYPE: j->out = O_FAILED; j->msg = xstrdup(g_exmsg ? g_exmsg : ""); break;
      case EX_TIMEOUT: j->out = O_TIMEDOUT; break;
      case EX_SUBSCRIPT: j->out = O_FAILED; j->msg = xstrdup("subscript (malformed input?)"); break;
      default: j->out = O_FAILED; j->fatal = true; j->msg = xstrdup(g_exmsg ? g_exmsg : ""); break;
    }
  }
  stage_setSelf(-1);
  g_has_deadline = false;
  cfg.nodeLimit = nodeLimit0;
  j->dt = now_sec() - t0;
  tc_proofSeq = 0;
}

/* a worker: its file of records (one for its life, emptied when a batch it begins is the first
   of the queue: every record of the batches before it merged), the batch it is on, and what its
   derivation starts from in that batch's module */
/* each worker's records in memory (format.c), read by the main thread for the merge */
#include "format.h"
static MBuf wBuf[MAX_WORKERS];
static TLS MBuf *wOut = NULL;
static TLS long wBatch = 0;
static TLS bool wShOn = false; static TLS long wShL = 0, wShT = 0;
static long envSize(const char *v, long d) { const char *e = getenv(v); return e ? atol(e) : d; }
void worker_init(void) {
  cfg = *g_mainCfg; cfg.nodeLimit = cfg.workerNodeLimit;
  term_threadInit(); level_threadInit(); tc_threadInit();
  im_init(&ctxTab, 4096); im_init(&closedW, 4096); im_init(&openCW, 4096);
}
/* a worker's facts, caches, conversions and nodes freed: at a batch's start, and after a proof
   when they take more than cfg.workerResetBytes or the heap is past cfg.heapGate. Its next
   proof starts its facts from 1 again and refers to none of before, so the merge, which maps a
   worker's facts as their records come, in job order, is not affected */
long g_workerResets = 0;
static void workerFree(void) {
  derivation_workerPhase(wOut, wShOn, wShL, wShT);
  im_clear(&closedW); im_clear(&openCW);
  /* its nodes: nothing refers to them now (main thread's nodes it read are not its own) */
  { const char *e = getenv("EXPOUND_RECLAIM"); if (!(e && strcmp(e, "0") == 0)) term_reclaim(false); else clearTemp(); }
}
/* a worker with no job left: what it has is of no use to the next module's proofs */
void worker_idle(void) { if (wOut && worker_bytes() > (1u << 24)) workerFree(); }

/* a module's queued proofs, checked by the workers, merged by the main thread in the module's
   order. Stages: all of them; those stopped at a limit (stoppedAtLimit), again one at a
   time; with EXPOUND_OVERLAP the failed ones again by a worker with nothing cached (without it
   the main thread does that, as run does) */
typedef struct PMod {
  PJob *jobs; int n;
  File *f; char *buf; ABlk *arena;
  bool shOn; long shLOff, shTOff;
  DerivationW *cw;                   /* EXPOUND_OVERLAP: the module's derivation, detached */
  int stage; int *idx; int nidx; char **msg0;
  ParBatch *b;
  double t0; int heapRetried, heapRetriedOk; int fatalK;
  Result *res; int nres, capres; bool ended;   /* the module's end in main.c reached */
  ModFinish finish; void *arg;
  struct PMod *next;
} PMod;

static long syncId = 0;   /* without overlap: each par_run a batch of its own (ids below 0) */
/* jobs run by a worker whose records are not merged yet: its buffer is emptied only at none.
   (A batch first in the queue is no sign of that: the head module's later stages are submitted
   after the next modules' batches, and merged before them.) */
static long wUnmerged[MAX_WORKERS];
/* EXPOUND_SCOPED: a proof's records refer to none of an earlier proof's, so a worker keeps nothing
   from one proof to the next */
static bool scopedJobs(void) { static int b = -1; if (b < 0) { const char *e = getenv("EXPOUND_SCOPED"); const char *f = getenv("EXPOUND_FREE_EACH"); b = (e && strcmp(e, "1") == 0) || (f && strcmp(f, "0") != 0); } return b; }
static void jobRun(PMod *pm, ParBatch *b, PJob *j, bool fresh) {
  long id = b ? par_batchId(b) : syncId;
  if (wBatch != id) {
    wBatch = id;
    cfg = *g_mainCfg; cfg.nodeLimit = cfg.workerNodeLimit;
    wShOn = pm->shOn; wShL = pm->shLOff; wShT = pm->shTOff;
    if (!wOut) { wOut = &wBuf[par_worker()]; mb_init(wOut, (size_t)envSize("EXPOUND_WORKER_RECORDS_GB", 64) << 30); }
    else if (__atomic_load_n(&wUnmerged[par_worker()], __ATOMIC_ACQUIRE) == 0) mb_reset(wOut);
    workerFree();
  } else if (fresh || scopedJobs()) workerFree();
  j->w = par_worker();
  j->off0 = (long long)wOut->len;
  derivation_jobStart();
  long s0[4] = {cfg.stackStops, cfg.nodeStops, cfg.bigNatStops, cfg.heapStops};
  proofCheck(pm->f, j);
  j->stops[0] = cfg.stackStops - s0[0]; j->stops[1] = cfg.nodeStops - s0[1];
  j->stops[2] = cfg.bigNatStops - s0[2]; j->stops[3] = cfg.heapStops - s0[3];
  j->off1 = (long long)wOut->len;
  __atomic_add_fetch(&wUnmerged[j->w], 1, __ATOMIC_RELEASE);
  /* its own past the limit, or the heap past the gate: freed */
  if (fresh || worker_bytes() > cfg.workerResetBytes || heap_used() > cfg.heapGate) { workerFree(); ATOMIC_ADD(g_workerResets, 1); }
  /* the proof tier past its limit, as maybeClear */
  else if ((!cfg.keepTerms && (long)tempCount() > cfg.tempLimit) || (long)cacheEntries() > cfg.tempLimit) {
    clearTemp(); clearCaches(); im_clear(&closedW); im_clear(&openCW);
  }
  g_wBytes[j->w] = 0;   /* not in a proof: not a candidate to stop */
}
/* stopped at the heap limit, other workers' proofs beside it, or at the node or time limit:
   checked again alone, after them. Not one at the stack limit or with a too large Nat */
static bool stoppedAtLimit(const PJob *j) {
  if (j->out != O_TIMEDOUT) return false;
  return j->stops[3] > 0 || (cfg.againNodeLimit > 0 && j->stops[0] == 0 && j->stops[2] == 0);
}
/* its first try is not counted, nor reported but in the log */
static void checkAgain(PJob *j) {
  printf("    %s: stopped at the %s limit after %.2f s, checked again alone\n", j->name,
         j->stops[3] > 0 ? "heap" : j->stops[1] > 0 ? "node" : "time", j->dt);
  cfg.heapStops -= j->stops[3]; cfg.nodeStops -= j->stops[1]; j->retry = true;
}
static void mergeRecords(PJob *j) {
  cfg.stackStops += j->stops[0]; cfg.nodeStops += j->stops[1]; cfg.bigNatStops += j->stops[2]; cfg.heapStops += j->stops[3];
  if (j->off1 > j->off0) {
    derivation_scopeBegin();
    derivation_mergeRangeMem(&wBuf[j->w], j->off0, j->off1, j->w);
    derivation_scopeEnd();
  }
  __atomic_sub_fetch(&wUnmerged[j->w], 1, __ATOMIC_RELEASE);
}
static void proofMerged(PJob *j) {
  mergeRecords(j);
  if (j->out != O_FAILED && (j->retry || !stoppedAtLimit(j))) report(j->name, j->out, NULL, j->dt);
}

/* without EXPOUND_OVERLAP: the module waits for its proofs */
static PMod *syncPM; static int *retryK = NULL, nRetry = 0;
/* the proofs from syncBase on. One stopped at a limit is checked again alone before those after
   it are merged, so that the records stay in the module's order (a record names only earlier
   ones: none of a later declaration): the later ones' records are dropped (syncHold) and they
   are checked once more after it */
static int syncBase = 0, syncFirst = -1; static bool syncHold = false;
static void proofJobS(int k) { jobRun(syncPM, NULL, &syncPM->jobs[syncBase + k], false); }
static void proofMergedS(int k) {
  PJob *j = &syncPM->jobs[syncBase + k];
  if (syncHold) { __atomic_sub_fetch(&wUnmerged[j->w], 1, __ATOMIC_RELEASE); return; }
  derivation_deferMerge(syncBase + k);   /* the main thread's declarations before this proof */
  if (stoppedAtLimit(j)) { syncHold = true; syncFirst = syncBase + k; }
  proofMerged(j);
}
static void proofJobR(int i) { jobRun(syncPM, NULL, &syncPM->jobs[retryK[i]], false); }
static void proofMergedR(int i) { proofMerged(&syncPM->jobs[retryK[i]]); }
static long statR0 = 0, statG0 = 0;
static void threadsLine(int n, double sum, double wall, int heapRetried, int heapRetriedOk) {
  extern long g_gateWaits;
  printf("    [threads] %d proofs, %.1f s of checking in %.1f s; workers freed after a proof %ld times, held at the heap gate %ld times; %d stopped at a limit checked again alone, %d then ok\n", n, sum, wall, g_workerResets - statR0, g_gateWaits - statG0, heapRetried, heapRetriedOk);
  statR0 = g_workerResets; statG0 = g_gateWaits;
}
static void freeJobs(void) {
  for (int k = 0; k < npj; k++) { free(pjobs[k].name); free(pjobs[k].msg); }
  npj = 0;
}
static void runProofsSync(File *f) {
  double t0 = now_sec();
  PMod pm; memset(&pm, 0, sizeof pm); pm.jobs = pjobs; pm.n = npj; pm.f = f;
  syncPM = &pm; stage_flush();
  int heapRetried = 0, heapRetriedOk = 0;
  retryK = xrealloc(retryK, (npj ? npj : 1) * sizeof(int));
  for (int start = 0; start < npj; ) {
    /* a batch is taken by the workers as a new one: their files emptied (each module's merge has
       ended before the next is submitted) */
    syncBase = start; syncHold = false; syncFirst = -1; syncId--;
    derivation_mergeBegin(&pm.shOn, &pm.shLOff, &pm.shTOff);
    par_run(npj - start, proofJobS, proofMergedS);
    derivation_mergeEnd();
    if (!syncHold) break;
    /* the one stopped at a limit (stoppedAtLimit): again alone, by a worker that frees its own
       after it; then those after it */
    nRetry = 1; retryK[0] = syncFirst;
    checkAgain(&pjobs[syncFirst]);
    derivation_mergeBegin(&pm.shOn, &pm.shLOff, &pm.shTOff);
    syncId--;
    par_runAlone(1, proofJobR, proofMergedR);
    derivation_mergeEnd();
    heapRetried++; if (pjobs[syncFirst].out == O_OK) heapRetriedOk++;
    start = syncFirst + 1;
  }
  /* the main thread's declarations after the last proof */
  derivation_mergeBegin(&pm.shOn, &pm.shLOff, &pm.shTOff);
  derivation_deferMerge(-1);
  derivation_mergeEnd();
  derivation_deferFinish();
  double wall = now_sec() - t0, sum = 0;
  for (int k = 0; k < npj; k++) sum += pjobs[k].dt;
  int fatalK = -1;
  for (int k = 0; k < npj; k++) {
    PJob *j = &pjobs[k];
    if (j->fatal) { if (fatalK < 0) fatalK = k; continue; }
    if (j->out != O_FAILED) continue;
    /* checked again, as run does, the caches dropped */
    char *m = j->msg ? xstrdup(j->msg) : xstrdup("");
    if (derivation_refused(m)) derivation_forgetFacts();
    clearEnvCaches(); clearTemp(); clearCaches(); forgetTemp(f);
    proofCheck(f, j);
    if (j->fatal) { if (fatalK < 0) fatalK = k; free(m); continue; }
    if (j->out == O_OK) { cfg.retried++; printf("    %s: failed, then checked after the caches were dropped: %.300s\n", j->name, m); }
    else cfg.retryFail++;
    free(m);
    report(j->name, j->out, j->out == O_FAILED ? (j->msg ? j->msg : "") : NULL, j->dt);
  }
  threadsLine(npj, sum, wall, heapRetried, heapRetriedOk);
  fflush(stdout);
  dropProofTier(f);
  if (fatalK >= 0) {
    PJob *j = &pjobs[fatalK];
    free(g_exmsg); g_exmsg = j->msg ? xstrdup(j->msg) : NULL;
    int ex = j->ex;
    freeJobs();
    throw_ex(ex);
  }
  freeJobs();
}

/* ---- EXPOUND_OVERLAP: the main thread goes on with the next modules while the workers check a
   module's proofs. The modules end in order (ovHead first): a module's records are merged into
   its detached derivation, its results reported and its end in main.c (finish) done once its
   proofs are. The workers see none of the environment tier (tc.c), and the tables they read
   are grown or freed only while they are paused (ov_pause) */
static PMod *ovHead = NULL, *ovTail = NULL;
static PMod *ovCur = NULL;   /* the module being read: its proofs, once queued */
static void swapIn(PMod *pm, Result **sr, int *sn, int *sc) {
  *sr = g_results; *sn = g_nresults; *sc = g_capresults;
  g_results = pm->res; g_nresults = pm->nres; g_capresults = pm->capres;
  derivation_mergeInto(pm->cw);
}
static void swapOut(PMod *pm, Result *sr, int sn, int sc) {
  derivation_mergeInto(NULL);
  pm->res = g_results; pm->nres = g_nresults; pm->capres = g_capresults;
  g_results = sr; g_nresults = sn; g_capresults = sc;
}
static void ovJob(ParBatch *b, int k) {
  PMod *pm = par_ctx(b);
  jobRun(pm, b, &pm->jobs[pm->idx[k]], pm->stage == 2);
}
static void ovDone(ParBatch *b, int k) {
  PMod *pm = par_ctx(b);
  PJob *j = &pm->jobs[pm->idx[k]];
  Result *sr; int sn, sc;
  swapIn(pm, &sr, &sn, &sc);
  if (pm->stage < 2) proofMerged(j);
  else {
    /* a failed proof checked again with nothing cached */
    mergeRecords(j);
    if (j->fatal) { if (pm->fatalK < 0) pm->fatalK = pm->idx[k]; }
    else {
      if (j->out == O_OK) { cfg.retried++; printf("    %s: failed, then checked after the caches were dropped: %.300s\n", j->name, pm->msg0[k]); }
      else cfg.retryFail++;
      report(j->name, j->out, j->out == O_FAILED ? (j->msg ? j->msg : "") : NULL, j->dt);
    }
  }
  swapOut(pm, sr, sn, sc);
}
static void ovSubmit(PMod *pm, int *idx, int n, bool alone) {
  free(pm->idx); pm->idx = idx; pm->nidx = n;
  pm->b = n > 0 ? par_submit(n, ovJob, ovDone, pm, alone) : NULL;
}
/* the module's proofs taken further: true once all are merged */
static bool ovAdvance(PMod *pm) {
  for (;;) {
    if (pm->b) {
      if (!par_pollBatch(pm->b)) return false;
      par_freeBatch(pm->b); pm->b = NULL;
    }
    if (pm->stage == 0) {
      pm->stage = 1;
      int *idx = xmalloc((pm->n ? pm->n : 1) * sizeof(int)), n = 0;
      for (int k = 0; k < pm->n; k++) if (stoppedAtLimit(&pm->jobs[k])) { checkAgain(&pm->jobs[k]); idx[n++] = k; }
      pm->heapRetried = n;
      ovSubmit(pm, idx, n, true);
    } else if (pm->stage == 1) {
      for (int i = 0; i < pm->nidx; i++) if (pm->jobs[pm->idx[i]].out == O_OK) pm->heapRetriedOk++;
      pm->stage = 2;
      int *idx = xmalloc((pm->n ? pm->n : 1) * sizeof(int)), n = 0;
      for (int k = 0; k < pm->n; k++) {
        PJob *j = &pm->jobs[k];
        if (j->fatal) { if (pm->fatalK < 0) pm->fatalK = k; continue; }
        if (j->out == O_FAILED) idx[n++] = k;
      }
      pm->msg0 = xcalloc(n ? n : 1, sizeof(char *));
      for (int i = 0; i < n; i++) pm->msg0[i] = xstrdup(pm->jobs[idx[i]].msg ? pm->jobs[idx[i]].msg : "");
      ovSubmit(pm, idx, n, false);
    } else return true;
  }
}
/* a module whose proofs are all merged and whose end main.c has reached: done */
static void ovFinish(PMod *pm) {
  if (pm->n > 0) {
    double sum = 0; for (int k = 0; k < pm->n; k++) sum += pm->jobs[k].dt;
    threadsLine(pm->n, sum, now_sec() - pm->t0, pm->heapRetried, pm->heapRetriedOk);
  }
  Result *sr; int sn, sc;
  swapIn(pm, &sr, &sn, &sc);
  derivation_mergeInto(NULL);
  if (pm->fatalK >= 0) {
    PJob *j = &pm->jobs[pm->fatalK];
    if (j->ex == EX_FAIL) printf("  module: reader failure %s\n", j->msg ? j->msg : "");
    else fatal("a proof's check failed: %s", j->msg ? j->msg : "");
  }
  derivation_finishDetached(pm->cw); pm->cw = NULL;
  for (int k = 0; k < pm->n; k++) { free(pm->jobs[k].name); free(pm->jobs[k].msg); }
  free(pm->jobs);
  if (pm->msg0) { for (int i = 0; i < pm->nidx; i++) free(pm->msg0[i]); free(pm->msg0); }
  free(pm->idx);
  if (pm->f) { free(pm->f->levels); free(pm->f->ex); free(pm->f); }
  free(pm->buf);
  while (pm->arena) { ABlk *n = pm->arena->next; free(pm->arena); pm->arena = n; }
  if (pm->finish) pm->finish(pm->arg);
  /* main.c's finish freed the results' strings */
  free(g_results);
  g_results = sr; g_nresults = sn; g_capresults = sc;
  free(pm);
}
/* the modules at the head whose proofs are done, ended; true if none is left */
bool overlap_poll(void) {
  static long seen = -1;
  seen = __atomic_load_n(&g_parDoneCount, __ATOMIC_ACQUIRE);
  while (ovHead && ovHead->ended && ovAdvance(ovHead)) {
    PMod *pm = ovHead; ovHead = pm->next; if (!ovHead) ovTail = NULL;
    ovFinish(pm);
  }
  (void)seen;
  return ovHead == NULL;
}
/* between declarations: only when a job has finished since */
static void overlap_pollQuick(void) {
  static long last = -1;
  long now = __atomic_load_n(&g_parDoneCount, __ATOMIC_ACQUIRE);
  if (now != last) { last = now; overlap_poll(); }
}
static int ovCount(void) { int n = 0; for (PMod *p = ovHead; p; p = p->next) n++; return n; }
/* until at most maxLeft modules wait for their proofs */
void overlap_wait(int maxLeft) {
  for (;;) {
    overlap_poll();
    if (ovCount() <= maxLeft || !ovHead) return;
    PMod *h = ovHead;
    if (h->b) par_waitBatch(h->b);
  }
}
/* while the heap is over limit: the oldest waiting module finished, one at a time */
void overlap_waitHeap(size_t limit) {
  while (ovHead && heap_used() > limit) { int n = ovCount(); overlap_wait(n - 1); g_ovHeapWaits++; }
}
long g_ovHeapWaits = 0;
/* main.c at a module's end: its results and the rest of its end (finish) wait for its proofs,
   and for the modules before it */
void overlap_moduleEnd(ModFinish finish, void *arg) {
  PMod *pm = ovCur; ovCur = NULL;
  if (!pm) { pm = xcalloc(1, sizeof *pm); pm->stage = 2; pm->fatalK = -1; }
  pm->res = g_results; pm->nres = g_nresults; pm->capres = g_capresults;
  g_results = NULL; g_nresults = 0; g_capresults = 0;
  pm->finish = finish; pm->arg = arg; pm->ended = true;
  if (ovTail) ovTail->next = pm; else ovHead = pm;
  ovTail = pm;
  overlap_poll();
}
static void runProofsOverlap(File *f) {
  PMod *pm = xcalloc(1, sizeof *pm);
  pm->t0 = now_sec(); pm->fatalK = -1;
  pm->jobs = xmalloc(npj * sizeof(PJob)); memcpy(pm->jobs, pjobs, npj * sizeof(PJob)); pm->n = npj; npj = 0;
  /* the file stays with the proofs (its expressions; the arena and source in load_module) */
  pm->f = xmalloc(sizeof(File)); *pm->f = *f; f->levels = NULL; f->ex = NULL; f->nex = f->nlevels = 0;
  derivation_mergeBegin(&pm->shOn, &pm->shLOff, &pm->shTOff);
  pm->cw = derivation_detach();
  /* no node of the environment tier left where a worker reads (a permanent node's type slot):
     the tier is freed at the module's end, while the workers go on */
  clearEnvCaches();
  int *idx = xmalloc((pm->n ? pm->n : 1) * sizeof(int));
  for (int k = 0; k < pm->n; k++) idx[k] = k;
  ovSubmit(pm, idx, pm->n, false);
  ovCur = pm;
}

static void runProofs(File *f) {
  if (npj == 0) return;
  dropProofTier(f);
  tc_mainPrepare();
  name_reserve(1 << 20);
  derivation_deferStop();
  if (g_overlap) runProofsOverlap(f); else runProofsSync(f);
}
/* a derivation is in the environment's order: what the main thread records after a queued proof
   is kept and merged in its place among the proofs, which run as one batch at the module's end
   (derivation.c, derivation_deferSeg). Not with EXPOUND_OVERLAP, where a module's proofs are merged after
   its end */
static void proofsBefore(File *f, Sx *x) {
  (void)f; (void)x;
  if (npj == 0 || !derivation_on || g_overlap) return;
  derivation_deferSeg(npj);
}

/* EXPOUND_NEEDED=<file of names>: definitions, theorems, opaque constants and axioms that are not
   listed are left out (the cone of a theorem by declaration); inductive types are all kept that can be
   declared with all their constructors (notWhole) */
static uint8_t *onlySet = NULL; static int capOnly = 0; static bool onlyInit = false; static long onlySkipped = 0;
static bool onlyListed(const char *name) { int id = name_intern(name); return id < capOnly && onlySet[id]; }
bool onlyWanted(const char *kind, const char *name) {
  if (!onlyInit) {
    onlyInit = true;
    const char *p = getenv("EXPOUND_NEEDED");
    FILE *in = p ? fopen(p, "rb") : NULL;
    if (p && !in) { printf("cannot read %s\n", p); exit(1); }
    if (in) {
      char *line = xmalloc(1 << 16);
      capOnly = 1 << 20; onlySet = xcalloc(capOnly, 1);
      while (fgets(line, 1 << 16, in)) {
        size_t n = strlen(line);
        while (n > 0 && (line[n - 1] == '\n' || line[n - 1] == '\r')) line[--n] = 0;
        if (n == 0) continue;
        int id = name_intern(line);
        if (id >= capOnly) { int nc = capOnly; while (nc <= id) nc *= 2; onlySet = xrealloc(onlySet, nc); memset(onlySet + capOnly, 0, nc - capOnly); capOnly = nc; }
        onlySet[id] = 1;
      }
      free(line); fclose(in);
    }
  }
  if (!onlySet) return true;
  if (strcmp(kind, "def") != 0 && strcmp(kind, "thm") != 0 && strcmp(kind, "opaque") != 0 && strcmp(kind, "axiom") != 0) return true;
  if (onlyListed(name)) return true;
  onlySkipped++;
  return false;
}
/* whether EXPOUND_NEEDED names it; without the setting, all are */
bool onlyNamed(const char *name) { onlyWanted("ind", name); return !onlySet || onlyListed(name); }
static void decl(File *f, const char *modName, Sx *sx) {
  if (sx->k != SX_L || sx->n == 0 || sx->l[0]->k != SX_A) { printf("    unknown declaration form\n"); return; }
  Sx **l = sx->l; int n = sx->n;
  DeclCtx c; memset(&c, 0, sizeof c); c.f = f; c.sx = sx; c.l = l; c.n = n;
  char kind[16]; int kn = l[0]->n < 15 ? l[0]->n : 15; memcpy(kind, l[0]->s, kn); kind[kn] = 0;
  c.kind = kind;
  if (isA(l[0], "size")) return;
  if (isA(l[0], "refused")) { report(sx_str(l[1]), O_FAILED, l[2]->s, 0.0); return; }
  bool isI[12] = {0};
  for (int k = 0; k < n && k < 12; k++) isI[k] = l[k]->k == SX_I;
  int64_t idxs[4096]; int nidx = 0;
  bool form = false;
  if ((isA(l[0], "def") || isA(l[0], "thm") || isA(l[0], "opaque")) && n >= 2) {
    char *nm = sx_str(l[1]);
    if (derivation_isDone(nm)) {
      if (!hashing() && !onlyWanted(kind, nm)) return;   /* a trusted module's too; for a level file every declaration is read */
      c.name = nm; c.done = true;
      if (isA(l[0], "def") && n == 6 && isI[3] && isI[4]) { c.lps = lpsOf(l[2], &c.nlps); idxs[0] = l[3]->i; idxs[1] = l[4]->i; nidx = 2; form = true; }
      else if ((isA(l[0], "thm") || isA(l[0], "opaque")) && n == 5 && isI[3]) { c.lps = lpsOf(l[2], &c.nlps); idxs[0] = l[3]->i; nidx = 1; form = true; }
      if (!form) { printf("    unknown declaration form\n"); return; }
      if (!g_trustModule) { convDone = true; nDoneIdx = 0; im_clear(&f->openC); }
      run(f, modName, &c, idxs, nidx);
      if (convDone) {
        convDone = false; im_clear(&f->openC);
        for (int k = 0; k < nDoneIdx; k++) f->ex[doneIdx[k]].closed = NULL;
      }
      return;
    }
  }
  if (isA(l[0], "axiom") && n == 4 && isI[3]) { idxs[0] = l[3]->i; nidx = 1; form = true; }
  else if (isA(l[0], "def") && n == 6 && isI[3] && isI[4]) { idxs[0] = l[3]->i; idxs[1] = l[4]->i; nidx = 2; form = true; }
  else if (isA(l[0], "thm") && n == 5 && isI[3] && isI[4]) { idxs[0] = l[3]->i; nidx = 1; if (!cfg.skipProofs) { idxs[1] = l[4]->i; nidx = 2; } form = true; }
  else if (isA(l[0], "opaque") && n == 5 && isI[3] && isI[4]) { idxs[0] = l[3]->i; idxs[1] = l[4]->i; nidx = 2; form = true; }
  else if (isA(l[0], "quot") && n == 4 && isI[3]) { idxs[0] = l[3]->i; nidx = 1; form = true; }
  else if (isA(l[0], "ind") && n == 8 && isI[3] && isI[4] && isI[5] && l[6]->k == SX_L && isI[7]) { idxs[0] = l[3]->i; nidx = 1; form = true; }
  else if (isA(l[0], "ctor") && n == 7 && isI[3] && isI[5] && isI[6]) { idxs[0] = l[3]->i; nidx = 1; form = true; }
  else if (isA(l[0], "rec") && n == 10 && isI[3] && isI[4] && isI[5] && isI[6] && isI[7] && isI[8] && l[9]->k == SX_L) {
    idxs[0] = l[3]->i; nidx = 1;
    for (int q = 0; q < l[9]->n; q++) {
      Sx *r = l[9]->l[q];
      if (r->k != SX_L || r->n != 3 || r->l[2]->k != SX_I) raise_fail("rule");
      if (nidx < 4096) idxs[nidx++] = r->l[2]->i;
    }
    form = true;
  }
  if (!form) { printf("    unknown declaration form\n"); return; }
  c.name = sx_str(l[1]);
  if (!onlyWanted(c.kind, c.name)) return;
  c.lps = lpsOf(l[2], &c.nlps);
  run(f, modName, &c, idxs, nidx);
}

/* after a declaration: the proof tier dropped past its limit, the environment caches past theirs */
static void maybeClear(File *f) {
  if ((!cfg.keepTerms && (long)tempCount() > cfg.tempLimit) || (long)cacheEntries() > cfg.tempLimit) {
    clearTemp(); clearCaches(); forgetTemp(f); cfg.clears++;
  }
  if ((long)envEntries() > cfg.envCacheLimit || (long)envGenCount() > cfg.envCacheLimit) {
    clearEnvCaches(); clearTemp(); clearCaches(); forgetTemp(f); cfg.envClears++;
  }
}
static void drain(File *f, const char *modName) {
  while (readyHead < nready) {
    Sx *x = ready[readyHead++];
    proofsBefore(f, x); decl(f, modName, x);
    maybeClear(f);
  }
  nready = readyHead = 0;
}

/* ---------------- a module of Lean's own export (ndjson.c) ---------------- */
/* its levels and expressions, numbered from 0 in the export's order, added to f as those of a module file are;
   its declarations as items of a module file. Lean's reader and ours then share all that follows */
static Sx *sxNew(int k) { Sx *x = malloc_m(sizeof(Sx)); memset(x, 0, sizeof *x); x->k = (uint8_t)k; return x; }
static Sx *sxAtom(const char *s) { Sx *x = sxNew(SX_A); x->s = s; x->n = (int)strlen(s); return x; }
static Sx *sxInt(int64_t i) { Sx *x = sxNew(SX_I); x->i = i; return x; }
static Sx *sxName(int c) { Sx *x = sxNew(SX_S); x->s = name_str(c); x->n = (int)strlen(x->s); return x; }
static Sx *sxList(int n) { Sx *x = sxNew(SX_L); x->n = n; x->l = malloc_m((n ? n : 1) * sizeof(Sx *)); return x; }
typedef struct { Nd *d; File *f; IMap lv, ex; int nlv, nex; uint32_t *todo; int ntodo, captodo; int str[4]; } NdBuild;
/* an item for addLevel or addExpr, which keep none of it but a literal's digits */
static Sx ndA(const char *s) { return (Sx){ .k = SX_A, .s = s, .n = (int)strlen(s) }; }
static Sx ndI(int64_t i) { return (Sx){ .k = SX_I, .i = i }; }
static Sx ndN(int c) { const char *s = name_str(c); return (Sx){ .k = SX_S, .s = s, .n = (int)strlen(s) }; }
static int ndLevel(NdBuild *b, uint32_t i) {
  uint64_t v; if (im_find(&b->lv, i, &v)) return (int)v;
  NdLevel *l = &b->d->levels[i]; Sx x[3]; Sx *r[3] = { x, x + 1, x + 2 }; int n = 2;
  switch (l->k) {
    case L_ZERO: x[0] = ndA("zero"); n = 1; break;
    case L_SUCC: { int a = ndLevel(b, l->a); x[0] = ndA("succ"); x[1] = ndI(a); break; }
    case L_PARAM: x[0] = ndA("param"); x[1] = ndN(nd_name(b->d, l->a)); break;
    default: { int a = ndLevel(b, l->a), c = ndLevel(b, l->b); x[0] = ndA(l->k == L_MAX ? "max" : "imax"); x[1] = ndI(a); x[2] = ndI(c); n = 3; }
  }
  addLevel(b->f, b->nlv, r, n); im_insert(&b->lv, i, (uint64_t)b->nlv); return b->nlv++;
}
static int u32Cmp(const void *a, const void *b) { uint32_t x = *(const uint32_t *)a, y = *(const uint32_t *)b; return x < y ? -1 : x > y; }
/* the levels of the expressions in todo made in the export's order: a derivation depends on the order they are made in */
static void ndLevels(NdBuild *b) {
  IMap seen; im_init(&seen, 256); uint32_t *v = NULL; int n = 0, cap = 0;
#define WANT(j) do { uint32_t j_ = (j); if (!im_find(&seen, j_, NULL)) { im_insert(&seen, j_, 1); if (n == cap) { cap = cap ? 2 * cap : 256; v = xrealloc(v, cap * sizeof *v); } v[n++] = j_; } } while (0)
  for (int k = 0; k < b->ntodo; k++) {
    NdExpr *e = &b->d->exprs[b->todo[k]];
    if (e->k == NE_SORT) WANT(e->a);
    else if (e->k == NE_CONST) for (uint32_t q = 0; q < e->c; q++) WANT(b->d->us[e->b + q]);
  }
  for (int k = 0; k < n; k++) { NdLevel l = b->d->levels[v[k]]; if (l.k == L_SUCC || l.k == L_MAX || l.k == L_IMAX) WANT(l.a); if (l.k == L_MAX || l.k == L_IMAX) WANT(l.b); }
#undef WANT
  if (n) qsort(v, (size_t)n, sizeof *v, u32Cmp);
  for (int k = 0; k < n; k++) ndLevel(b, v[k]);
  free(v); im_free(&seen);
}
static int ndAdd(NdBuild *b, Sx *x, int n) { Sx *r[5]; for (int k = 0; k < n; k++) r[k] = x + k; addExpr(b->f, b->nex, r, n); return b->nex++; }
static int ndConst(NdBuild *b, const char *name, const uint32_t *us, int n) {
  Sx x[3], *ls = sxList(n); for (int k = 0; k < n; k++) ls->l[k] = sxInt(ndLevel(b, us[k]));
  x[0] = ndA("const"); x[1] = (Sx){ .k = SX_S, .s = name, .n = (int)strlen(name) }; x[2] = *ls; return ndAdd(b, x, 3);
}
static int ndTwo(NdBuild *b, const char *k, int a, int c) { Sx x[3] = { ndA(k), ndI(a), ndI(c) }; return ndAdd(b, x, 3); }
/* a string: String.ofList of its characters, each Char.ofNat of its number, as our exporter writes it */
static int ndString(NdBuild *b, const char *s, uint32_t n) {
  static const uint32_t zero = 0;
  if (b->str[0] < 0) {
    int ch = ndConst(b, "Char", NULL, 0);
    b->str[1] = ndTwo(b, "app", ndConst(b, "List.nil", &zero, 1), ch); b->str[2] = ndTwo(b, "app", ndConst(b, "List.cons", &zero, 1), ch);
    b->str[3] = ndConst(b, "Char.ofNat", NULL, 0); b->str[0] = ndConst(b, "String.ofList", NULL, 0);
  }
  int r = b->str[1];
  for (uint32_t e = n; e > 0; ) {
    uint32_t st = e - 1; while (st > 0 && ((unsigned char)s[st] & 0xC0) == 0x80) st--;
    unsigned char c = (unsigned char)s[st]; uint32_t len = e - st, want = c < 0x80 ? 1 : c < 0xE0 ? 2 : c < 0xF0 ? 3 : 4;
    if (len != want || (c >= 0x80 && c < 0xC2) || c > 0xF4) raise_fail("a string is not UTF-8");
    uint32_t u = want == 1 ? c : c & (0x7Fu >> want); for (uint32_t k = st + 1; k < e; k++) u = u << 6 | ((unsigned char)s[k] & 0x3F);
    char *t = malloc_m(12); Sx x[2] = { ndA("natlit"), { .k = SX_I, .s = t, .n = snprintf(t, 12, "%u", u) } };
    r = ndTwo(b, "app", ndTwo(b, "app", b->str[2], ndTwo(b, "app", b->str[3], ndAdd(b, x, 2))), r); e = st;
  }
  return ndTwo(b, "app", b->str[0], r);
}
static void ndExpr(NdBuild *b, uint32_t i) {
  Nd *d = b->d; NdExpr e = d->exprs[i]; Sx x[5]; int r;
#define AT(j) ({ uint64_t v_; if (!im_find(&b->ex, (j), &v_)) raise_subscript(); ndI((int64_t)v_); })
  switch (e.k) {
    case NE_BVAR: x[0] = ndA("bvar"); x[1] = ndI(e.a); r = ndAdd(b, x, 2); break;
    case NE_SORT: x[1] = ndI(ndLevel(b, e.a)); x[0] = ndA("sort"); r = ndAdd(b, x, 2); break;
    case NE_CONST: r = ndConst(b, name_str(implNd ? nd_implName(nd_constName(d, e.a)) : nd_constName(d, e.a)), d->us + e.b, (int)e.c); break;
    case NE_APP: case NE_LAM: case NE_PI: x[0] = ndA(e.k == NE_APP ? "app" : e.k == NE_LAM ? "lam" : "pi"); x[1] = AT(e.a); x[2] = AT(e.b); r = ndAdd(b, x, 3); break;
    case NE_LET: x[0] = ndA("let"); x[1] = AT(e.a); x[2] = AT(e.b); x[3] = AT(e.c); x[4] = ndI(0); r = ndAdd(b, x, 5); break;
    case NE_PROJ: x[0] = ndA("proj"); x[1] = ndN(nd_constName(d, e.a)); x[2] = ndI(e.b); x[3] = AT(e.c); r = ndAdd(b, x, 4); break;
    case NE_NAT: x[0] = ndA("natlit"); x[1] = (Sx){ .k = SX_I, .s = d->text + e.a, .n = (int)e.b }; r = ndAdd(b, x, 2); break;
    default: r = ndString(b, d->text + e.a, e.b);
  }
#undef AT
  im_insert(&b->ex, i, (uint64_t)r);
}
static void ndWant(NdBuild *b, uint32_t i) {
  if (im_find(&b->ex, i, NULL)) return;
  if (b->ntodo == b->captodo) { b->captodo = b->captodo ? 2 * b->captodo : 4096; b->todo = xrealloc(b->todo, b->captodo * sizeof(uint32_t)); }
  im_insert(&b->ex, i, 0); b->todo[b->ntodo++] = i;
}
static Sx *ndNames(Nd *d, const uint32_t *v, int n, bool consts) { Sx *l = sxList(n); for (int k = 0; k < n; k++) l->l[k] = sxName(consts ? nd_constName(d, v[k]) : nd_name(d, v[k])); return l; }
static bool ndHasValue(const NdDecl *x) { return x->kind == ND_DEF || x->kind == ND_THM || x->kind == ND_OPAQUE; }
static Sx **exportModule(File *f, const char *path, int *ndecls) {
  Nd *d = nd_open(path); NdModule *m = nd_module(d, path);
  if (!m) raise_fail("the export has no such module");
  NdBuild B; memset(&B, 0, sizeof B); NdBuild *b = &B; b->d = d; b->f = f; b->str[0] = -1; im_init(&b->lv, 256); im_init(&b->ex, 4096);
  implNd = NULL; if (getenv("EXPOUND_IMPLEMENTATIONS")) { implNd = nd_plain(d); nd_projFns(implNd); }
  NdDecl *ds = xmalloc((size_t)(m->n ? m->n : 1) * sizeof(NdDecl)); int *names = xmalloc((size_t)(m->n ? m->n : 1) * sizeof(int)), nd = 0;
  for (int q = 0; q < m->n; q++) {
    if (!nd_need(d, m->decls[q])) continue;
    if (!implNd) { ds[nd] = d->decls[m->decls[q]]; names[nd] = nd_constName(d, ds[nd].name); nd++; }
    else if (nd_implemented(d, m->decls[q], &ds[nd], &names[nd])) nd++;
    else continue;
    if (!ds[nd - 1].left) continue;
    if (nd_theorems() || (getenv("EXPOUND_NEEDED") && onlyNamed(name_str(names[nd - 1])))) ds[nd - 1].bad = "the level file has no levels for it"; else nd--;
  }
  for (int q = 0; q < nd; q++) {
    NdDecl *x = &ds[q]; ndWant(b, x->type);
    if (ndHasValue(x) && !(x->kind == ND_THM && cfg.skipProofs)) ndWant(b, x->value);
    if (x->kind == ND_REC) for (int k = 0; k < x->nlist; k++) ndWant(b, x->list[3 * k + 2]);
  }
  for (int at = 0; at < b->ntodo; at++) {
    NdExpr e = d->exprs[b->todo[at]];
    switch (e.k) {
      case NE_APP: case NE_LAM: case NE_PI: ndWant(b, e.a); ndWant(b, e.b); break;
      case NE_LET: ndWant(b, e.a); ndWant(b, e.b); ndWant(b, e.c); break;
      case NE_PROJ: ndWant(b, e.c); break;
      default: break;
    }
  }
  /* an expression comes after its parts in the export */
  qsort(b->todo, (size_t)b->ntodo, sizeof(uint32_t), u32Cmp);
  ndLevels(b);
  for (int k = 0; k < b->ntodo; k++) ndExpr(b, b->todo[k]);
  Sx **decls = xmalloc((nd ? nd : 1) * sizeof(Sx *));
#define AT(j) ({ uint64_t v_; if (!im_find(&b->ex, (j), &v_)) raise_subscript(); sxInt((int64_t)v_); })
  static const char *const kinds[] = { "axiom", "def", "thm", "opaque", "quot", "ind", "ctor", "rec" };
  for (int q = 0; q < nd; q++) {
    NdDecl *x = &ds[q]; Sx *s = sxList(10); Sx **l = s->l; int n = 4; decls[q] = s;
    l[0] = sxAtom(kinds[x->kind]); l[1] = sxName(names[q]);
    if (x->bad) { l[0] = sxAtom("refused"); l[2] = sxAtom(x->bad); s->n = 3; continue; }
    l[2] = ndNames(d, x->lps, x->nlps, false); l[3] = AT(x->type);
    if (ndHasValue(x)) l[n++] = x->kind == ND_THM && cfg.skipProofs ? sxInt(0) : AT(x->value);
    switch (x->kind) {
      case ND_DEF: l[n++] = x->hint == -1 ? sxAtom("abbrev") : x->hint == -2 ? sxAtom("opaque") : sxInt(x->hint); break;
      case ND_IND: l[n++] = sxInt(x->np); l[n++] = sxInt(x->ni); l[n++] = ndNames(d, x->list, x->nlist, true); l[n++] = sxInt(x->flag); break;
      case ND_CTOR: l[n++] = sxName(nd_constName(d, x->value)); l[n++] = sxInt(x->np); l[n++] = sxInt(x->nf); break;
      case ND_REC: {
        l[n++] = sxInt(x->np); l[n++] = sxInt(x->ni); l[n++] = sxInt(x->nmot); l[n++] = sxInt(x->nmin); l[n++] = sxInt(x->flag);
        Sx *rs = sxList(x->nlist); l[n++] = rs;
        for (int k = 0; k < x->nlist; k++) { Sx *r = sxList(3); rs->l[k] = r; r->l[0] = sxName(nd_constName(d, x->list[3 * k])); r->l[1] = sxInt(x->list[3 * k + 1]); r->l[2] = AT(x->list[3 * k + 2]); }
        break;
      }
      default: break;
    }
    s->n = n;
  }
#undef AT
  im_free(&b->lv); im_free(&b->ex); free(b->todo);
  free(ds); free(names); *ndecls = nd; return decls;
}

/* at the end of a module: the declarations that are not hashed yet (one that failed before its value was read, or waits for
   a constant that never came) without their constants; what cannot be read then is left out. The conversions are forgotten */
static void hashRest(File *f, const char *modName, Sx **decls, int n) {
  for (int q = 0; q < n; q++) {
    Sx *x = decls[q]; if ((x->n && isA(x->l[0], "size")) || im_find(&hashSeen, (uint64_t)(uintptr_t)x, NULL)) continue;
    const char *why = "not a declaration that this program knows"; Handler h;
    if (x->n == 3 && isA(x->l[0], "refused")) why = x->l[2]->s;
    else {
      hashLate = convDone = true; nDoneIdx = 0; im_clear(&f->openC);
      if (TRY(h)) { decl(f, modName, x); try_pop(&h); } else why = g_ex == EX_UNKNOWN ? name_str(g_exconst) : g_exmsg ? g_exmsg : "it cannot be read";
      hashLate = convDone = cfg.inProof = false; im_clear(&f->openC); for (int k = 0; k < nDoneIdx; k++) f->ex[doneIdx[k]].closed = NULL;
    }
    if (im_find(&hashSeen, (uint64_t)(uintptr_t)x, NULL)) continue;
    Str b; str_init(&b); str_addf(&b, "%s of module %s", x->n >= 2 ? sx_str(x->l[1]) : "an item", modName); hash_left(b.s, why); str_free(&b);
  }
  levelsModuleEnd(decls, n);
}

/* With EXPOUND_NEEDED, inductive types that the list does not name, of which a constructor is not in the module or names (its type
   does) what nothing declares, as the list does not have it either: a derivation would have a type without its constructor. The type
   with its constructors and recursors is left out: gone[q] for each of these items. The types of a block stay or go together; a type
   that another one needs and that goes takes that one with it */
static const char *baseOf(const char *rec) {   /* T of T.rec and T.rec_1 */
  const char *p = NULL; for (const char *q = rec; (q = strstr(q, ".rec")) != NULL; q++) if (q[4] == 0 || q[4] == '_') p = q;
  if (!p) return rec;
  char *r = malloc_m((size_t)(p - rec) + 1); memcpy(r, rec, (size_t)(p - rec)); r[p - rec] = 0; return r;
}
static bool *notWhole(File *f, Sx **decls, int n) {
  bool *gone = xcalloc(n ? n : 1, sizeof(bool)); onlyNamed("");
  if (!onlySet || hashing()) return gone;
  int *grp = xmalloc((n ? n : 1) * sizeof(int)), ng = 0; bool prev = false; IMap at, gOf; im_init(&at, 1024); im_init(&gOf, 256);
#define NM(q) sx_str(decls[q]->l[1])
#define KIND(q, k) (decls[q]->n >= 2 && isA(decls[q]->l[0], k))
  for (int q = 0; q < n; q++) {
    grp[q] = -1; if (decls[q]->n < 2 || isA(decls[q]->l[0], "refused")) { prev = false; continue; }
    im_update(&at, (uint64_t)name_intern(NM(q)), (uint64_t)q);
    if (KIND(q, "ind") && decls[q]->n == 8) { if (!prev) ng++; prev = true; grp[q] = ng - 1; im_update(&gOf, (uint64_t)name_intern(NM(q)), (uint64_t)grp[q]); } else prev = false;
  }
  bool *stay = xcalloc(ng ? ng : 1, sizeof(bool)), *out = xcalloc(ng ? ng : 1, sizeof(bool));
  for (int q = 0; q < n; q++) {
    uint64_t g; const char *of = KIND(q, "ctor") && decls[q]->n == 7 ? sx_str(decls[q]->l[4]) : KIND(q, "rec") ? baseOf(NM(q)) : NULL;
    if (of && im_find(&gOf, (uint64_t)name_intern(of), &g)) grp[q] = (int)g;
    if (grp[q] >= 0 && onlyListed(NM(q))) stay[grp[q]] = true;
  }
  for (bool some = true; some; ) {
    some = false;
    for (int q = 0; q < n; q++) {
      int g = grp[q]; if (g < 0 || stay[g] || out[g] || KIND(q, "rec")) continue;
      int lack = -1; uint64_t v;
#define THERE(c) (lookup(c) || (im_find(&at, (uint64_t)(c), &v) && (grp[v] >= 0 ? !out[grp[v]] : KIND(v, "quot") || onlyListed(name_str(c)))))
      if (KIND(q, "ind")) for (int k = 0; k < decls[q]->l[6]->n && lack < 0; k++) { int c = name_intern(sx_str(decls[q]->l[6]->l[k])); if (!THERE(c)) lack = c; }
      IMap seen; im_init(&seen, 64); int cap = 64, m = 0, *st = xmalloc(cap * sizeof(int)); if (decls[q]->l[3]->k == SX_I) st[m++] = (int)decls[q]->l[3]->i;
      while (m > 0 && lack < 0) {
        int i = st[--m]; if (im_find(&seen, (uint64_t)i, NULL)) continue;
        im_insert(&seen, (uint64_t)i, 1); Expr *e = exprAt(f, i);
        if ((e->r == RC || e->r == RJ) && !THERE(e->a)) lack = e->a;
        if (m + 3 > cap) { cap *= 2; st = xrealloc(st, cap * sizeof(int)); }
        if (e->r == RA || e->r == RL || e->r == RP) { st[m++] = e->a; st[m++] = e->b; }
        else if (e->r == RLET) { st[m++] = e->a; st[m++] = e->b; st[m++] = e->c; }
        else if (e->r == RJ) st[m++] = e->c;
      }
      free(st); im_free(&seen);
      if (lack < 0) continue;
      out[g] = some = true; if (!g_trustModule) printf("    %s: left out, not needed and not whole (no %s)\n", NM(q), name_str(lack));
    }
  }
  for (int q = 0; q < n; q++) gone[q] = grp[q] >= 0 && out[grp[q]];
#undef THERE
#undef KIND
#undef NM
  free(grp); free(stay); free(out); im_free(&at); im_free(&gOf); return gone;
}

static int groupCounter = 0;
static bool initDone = false;
void load_module(const char *path, const char *modName) {
  if (!initDone) { im_init(&ctxTab, 4096); im_init(&groupOf, 1024); im_init(&groups, 1024); im_share(&groupOf); im_share(&groups); initDone = true; }
  bool nd = nd_isPath(path); char *buf = NULL; size_t rd = 0;
  if (!nd) {
  FILE *in = fopen(path, "rb");
  if (!in) { free(g_exmsg); g_exmsg = xstrdup("cannot read"); throw_ex(EX_FAIL + 100); }
  fseek(in, 0, SEEK_END); long sz = ftell(in); fseek(in, 0, SEEK_SET);
  buf = xmalloc(sz + 1); rd = fread(buf, 1, sz, in); fclose(in); buf[rd] = 0;
  if (getenv("EXPOUND_STOP_UNREAD") && (sz < 0 || rd != (size_t)sz)) raise_fail("module file: not read to its end");
  }
  src = buf; srclen = rd; pos = 0;
  File F; memset(&F, 0, sizeof F); File *f = &F;
  im_init(&f->openC, 4096);
  im_clear(&ctxTab); ctxCounter = 0;
  bool prevInd = false;
  Handler h;
  if (TRY(h)) {
    ws();
    if (!nd) { if (peekc() == '(') pos++; else raise_fail("module file: no ("); }
    /* first the levels and expressions, which are only stored, and the declarations in order;
       then the declarations, the equations of implemented recursors (ImplAux.Iota.*, rules for
       whnf, see tc.c) first: each waits for what it refers to and is then checked before the
       declarations that need its rule, which the module may list earlier */
    Sx **decls = NULL; int ndecls = 0, capdecls = 0;
    implNd = NULL;
    if (nd) decls = exportModule(f, path, &ndecls);
    else for (;;) {
      ws();
      if (pos >= srclen && getenv("EXPOUND_STOP_UNREAD")) raise_fail("module file: cut off, no ) at its end");
      if (pos >= srclen || peekc() == ')') break;
      Sx *x = item();
      if (x->k != SX_L) raise_fail("bad item");
      if (x->n >= 2 && isA(x->l[0], "L") && x->l[1]->k == SX_I) { addLevel(f, x->l[1]->i, x->l + 2, x->n - 2); }
      else if (x->n >= 2 && isA(x->l[0], "E") && x->l[1]->k == SX_I) { addExpr(f, x->l[1]->i, x->l + 2, x->n - 2); }
      else if (x->n >= 1 && isA(x->l[0], "size")) { }
      else {
        if (ndecls == capdecls) { capdecls = capdecls ? 2 * capdecls : 1024; decls = xrealloc(decls, capdecls * sizeof(Sx *)); }
        decls[ndecls++] = x;
      }
    }
    /* done: checked or waiting; eager: an equation, or pulled forward for one: what such a
       declaration waits for is checked at once if the module declares it later (definitions,
       theorems, opaques, axioms; not inductive types, which keep their groups) */
    bool *done = notWhole(f, decls, ndecls);
    bool *eager = xcalloc(ndecls ? ndecls : 1, sizeof(bool));
    IMap posOf; im_init(&posOf, 1024);
    if (g_trustModule && hashing()) { levelsModule(decls, ndecls, modName); if (nd) nd_open(path)->hashed = true; }
    for (int q = 0; q < ndecls; q++) {
      Sx *x = decls[q];
      if (x->n >= 2 && x->l[1]->k == SX_S && (isA(x->l[0], "def") || isA(x->l[0], "thm") || isA(x->l[0], "opaque") || isA(x->l[0], "axiom")))
        im_update(&posOf, (uint64_t)name_intern(sx_str(x->l[1])), (uint64_t)q);
    }
    early.decls = decls; early.done = done; early.eager = eager; early.posOf = &posOf;
    #define PULL_EAGER() do { \
      bool found = true; \
      while (found) { \
        found = false; \
        for (int k = 0; k < npending && !found; k++) { \
          uint64_t pv, qv; \
          if (!im_find(&posOf, (uint64_t)name_intern(pending[k].name), &pv) || !eager[pv]) continue; \
          if (!im_find(&posOf, (uint64_t)pending[k].c, &qv) || done[qv]) continue; \
          done[qv] = eager[qv] = true; found = true; \
          prevInd = false; proofsBefore(f, decls[qv]); decl(f, modName, decls[qv]); maybeClear(f); drain(f, modName); if (g_overlap) overlap_pollQuick(); \
        } \
      } \
    } while (0)
    for (int q = 0; q < ndecls; q++) {
      Sx *x = decls[q];
      /* the equations of implemented recursors, and those of the operations on Nat that the
         checker computes on literals (ImplAux.NatOp), before the declarations that use them */
      if (x->n >= 2 && isA(x->l[0], "thm") && x->l[1]->k == SX_S &&
          (strncmp(sx_str(x->l[1]), "ImplAux.Iota.", 13) == 0 || strncmp(sx_str(x->l[1]), "ImplAux.NatOp.", 14) == 0)) {
        done[q] = eager[q] = true; prevInd = false; proofsBefore(f, x); decl(f, modName, x); maybeClear(f); drain(f, modName);
      }
    }
    for (int q = 0; q < ndecls; q++) {
      Sx *x = decls[q];
      if (done[q]) continue;
      done[q] = true;
      PULL_EAGER();
      if (x->n >= 2 && isA(x->l[0], "ind")) {
        int cI = name_intern(sx_str(x->l[1]));
        if (!prevInd) groupCounter++;
        prevInd = true;
        im_insert(&groupOf, cI, groupCounter);
        uint64_t gv; IList *old = im_find(&groups, groupCounter, &gv) ? (IList *)(uintptr_t)gv : NULL;
        IList *nl = palloc(sizeof(IList)); nl->n = (old ? old->n : 0) + 1; nl->v = palloc(nl->n * sizeof(int));
        for (int k = 0; k + 1 < nl->n; k++) nl->v[k] = old->v[k];
        nl->v[nl->n - 1] = cI;
        im_insert(&groups, groupCounter, (uint64_t)(uintptr_t)nl);
        proofsBefore(f, x); decl(f, modName, x); maybeClear(f); drain(f, modName); if (g_overlap) overlap_pollQuick();
        continue;
      } else { prevInd = false; proofsBefore(f, x); decl(f, modName, x); maybeClear(f); drain(f, modName); if (g_overlap) overlap_pollQuick(); continue; }
    }
    PULL_EAGER();
    #undef PULL_EAGER
    early.decls = NULL;
    runProofs(f);
    if (g_trustModule && hashing()) hashRest(f, modName, decls, ndecls);
    if (ovCur) { ovCur->buf = buf; buf = NULL; ovCur->arena = marena; marena = NULL; }
    free(done); free(eager); im_free(&posOf); free(decls);
    try_pop(&h);
  } else {
    early.decls = NULL;
    for (int k = 0; k < npj; k++) { free(pjobs[k].name); free(pjobs[k].msg); }
    npj = 0;
    free(buf); marena_free(); im_free(&f->openC); free(f->levels); free(f->ex); free(f->tempIdx);
    rethrow();
  }
  /* waiting declarations whose constant never came: failures, newest first */
  for (int k = npending - 1; k >= 0; k--) {
    char msg[4096]; snprintf(msg, sizeof msg, "unknown constant %s", name_str(pending[k].c));
    addResult(pending[k].name, O_FAILED, msg, 0.0);
    free(pending[k].name);
  }
  /* a structure without its constructor (a level file leaves out what nothing uses): Lean needs none, but the second checker makes the
     structure's value from the constructor's type */
  for (int k = 0; derivation_on && !g_trustModule && k < g_nresults; k++) {
    Result *r = &g_results[k]; CDecl *d = r->kind == O_OK ? lookup(name_intern(r->name)) : NULL;
    if (!d || d->kind != C_IND || d->nctors != 1 || d->ni != 0 || d->isRec || lookup(d->ctors[0])) continue;
    char msg[4096]; snprintf(msg, sizeof msg, "a structure without its constructor %s", name_str(d->ctors[0]));
    r->kind = O_FAILED; r->msg = xstrdup(msg); printf("    %s: FAIL %s\n", r->name, msg);
  }
  npending = 0;
  free(buf); marena_free(); im_free(&f->openC); free(f->levels); free(f->ex); free(f->tempIdx);
}
