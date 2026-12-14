/* Reading a module file and checking its declarations (loader.sml). */
#include "mlc.h"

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
    if (!defeq(varTy(v), ta)) {
      Str b; str_init(&b); char *s;
      str_add(&b, "argument type mismatch: ");
      s = term_str(cfg.errDepth - 1, a); str_add(&b, s); free(s);
      str_add(&b, " : "); s = term_str(cfg.errDepth, tyOf(a)); str_add(&b, s); free(s);
      str_add(&b, " expected "); s = term_str(cfg.errDepth, varTy(v)); str_add(&b, s); free(s);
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
  if (vo && !defeq(tyOf(vo), a)) err("let value type mismatch");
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
static IMap ctxTab;
static uint32_t ctxCounter = 0;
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
static Term *conv(File *f, int i, const Ctx *ctx) {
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
      Term *r = cConst(e.a, ls, e.b);
      srelease(m); return r;
    }
    case RA: { Term *a = conv(f, e.a, ctx); Term *b = conv(f, e.b, ctx); return cApp(a, b); }
    case RL: case RP: {
      int h = exprAt(f, e.b)->height + 1;
      Term *v = cVar(h, conv(f, e.a, ctx), NULL);
      Ctx c2 = { v, ctx };
      Term *b = conv(f, e.b, &c2);
      return e.r == RL ? mkLam(v, b) : cPi(v, b);
    }
    case RLET: {
      int h = exprAt(f, e.c)->height + 1;
      Term *ty = conv(f, e.a, ctx);
      Term *val = conv(f, e.b, ctx);
      Term *v = cVar(h, ty, val);
      Ctx c2 = { v, ctx };
      return mkLet(v, conv(f, e.c, &c2));
    }
    case RN: {
      char *s = salloc(e.natn + 1); memcpy(s, e.nat, e.natn); s[e.natn] = 0;
      mpz_t z; mpz_init_set_str(z, s, 10); Term *r = mkLit(z); mpz_clear(z); return r;
    }
    case RJ: { Term *x = conv(f, e.c, ctx); return cProj(e.a, e.b, x); }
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

static void add(const char *name, int *lps, int nlps, Term *ty, CDecl *d) {
  promote(ty);
  if (d->kind == C_DEF) promote(d->value);
  if (d->kind == C_REC) for (int k = 0; k < d->nrules; k++) promote(d->rules[k].rhs);
  d->lps = lps; d->nlps = nlps; d->ty = ty;
  int c = name_intern(name);
  addDecl(c, d);
  /* the waiting declarations of c, newest first, to the ready queue */
  int k2 = 0;
  Pending *keep = xmalloc((npending ? npending : 1) * sizeof(Pending));
  for (int k = npending - 1; k >= 0; k--) {
    if (pending[k].c == c) {
      if (nready == capready) { capready = capready ? 2 * capready : 64; ready = xrealloc(ready, capready * sizeof(Sx *)); }
      ready[nready++] = pending[k].sx;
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

static void certStatement(const char *name, const char *kind, int *lps, int nlps, Term *t) {
  if (cert_on && !cert_isDone(name)) { int r = tyFact(t); cert_decl(name, kind, lps, nlps, t, NULL, &r, 1); }
}
static void certValue(const char *name, const char *kind, int *lps, int nlps, Term *t, Term *value) {
  if (cert_on && !cert_isDone(name)) {
    int r[3]; r[0] = tyFact(value); r[1] = cert_get(tyOf(value), t); r[2] = tyFact(t);
    cert_decl(name, kind, lps, nlps, t, value, r, 3);
  }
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

/* the body of a declaration: its outcome (exceptions pass through) */
static OutKind body(DeclCtx *c) {
  File *f = c->f; Sx **l = c->l;
  if (c->done) {
    /* reuse: added as it is, unchecked */
    /* SML: add (name, lps, convType f tyi, info ()): the value after the type */
    Term *t = convType(f, (int)l[3]->i);
    CDecl *d;
    if (strcmp(c->kind, "def") == 0) { d = newDecl(C_DEF); d->value = conv(f, (int)l[4]->i, NULL); d->height = hintHeight(l[5]); }
    else d = newDecl(strcmp(c->kind, "thm") == 0 ? C_THM : C_OPQ);
    add(c->name, c->lps, c->nlps, t, d);
    cert_skipped++;
    return O_OK;
  }
  if (strcmp(c->kind, "axiom") == 0) {
    Term *t = convType(f, (int)l[3]->i);
    add(c->name, c->lps, c->nlps, t, newDecl(C_AX));
    certStatement(c->name, "axiom", c->lps, c->nlps, t);
    return O_OK;
  }
  if (strcmp(c->kind, "def") == 0) {
    Term *t = convType(f, (int)l[3]->i);
    Term *value = conv(f, (int)l[4]->i, NULL);
    if (defeq(tyOf(value), t)) {
      certValue(c->name, "def", c->lps, c->nlps, t, value);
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
        add(c->name, c->lps, c->nlps, t, newDecl(C_THM));
        Expr *e = exprAt(f, vi);
        if (e->r == RS) {
          if (lv_isZero(levelAt(f, e->a))) res = O_NOPROOF;
          else { free(g_exmsg); g_exmsg = xstrdup("proof does not prove the statement"); res = O_FAILED; }
        } else {
          cfg.inProof = true;
          Handler h2; bool okp = false;
          if (TRY(h2)) {
            Term *value = conv(f, vi, NULL);
            okp = defeq(tyOf(value), t);
            if (okp) certValue(c->name, "thm", c->lps, c->nlps, t, value);
            try_pop(&h2);
          } else { cfg.inProof = false; rethrow(); }
          cfg.inProof = false;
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
    if (defeq(tyOf(value), t)) { certValue(c->name, "opaque", c->lps, c->nlps, t, value); return O_OK; }
    free(g_exmsg); g_exmsg = xstrdup("value does not have the declared type");
    return O_FAILED;
  }
  if (strcmp(c->kind, "quot") == 0) {
    int k = strcmp(c->name, "Quot") == 0 ? 0 : strcmp(c->name, "Quot.mk") == 0 ? 1 : strcmp(c->name, "Quot.lift") == 0 ? 2 : 3;
    Term *t = convType(f, (int)l[3]->i);
    CDecl *d = newDecl(C_QUOT); d->quot = k;
    add(c->name, c->lps, c->nlps, t, d);
    certStatement(c->name, "quot", c->lps, c->nlps, t);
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
    certStatement(c->name, "ind", c->lps, c->nlps, t);
    return O_OK;
  }
  if (strcmp(c->kind, "ctor") == 0) {
    Term *t = convType(f, (int)l[3]->i);
    CDecl *d = newDecl(C_CTOR); d->ind = name_intern(sx_str(l[4])); d->np = (int)l[5]->i; d->nf = (int)l[6]->i;
    add(c->name, c->lps, c->nlps, t, d);
    checkCtor(t, d->ind, d->np, d->nf);
    certStatement(c->name, "ctor", c->lps, c->nlps, t);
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
    certStatement(c->name, "rec", c->lps, c->nlps, t);
    return O_OK;
  }
  return O_OK;
}

static OutKind attempt(DeclCtx *c, const int64_t *idxs, int nidx) {
  Handler h; volatile OutKind r;
  if (TRY(h)) {
    checkLps(c->f, c->lps, c->nlps, idxs, nidx);
    r = body(c);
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
static void run(File *f, const char *modName, DeclCtx *c, const int64_t *idxs, int nidx) {
  double t0 = now_sec();
  g_deadline = t0 + cfg.declTime; g_has_deadline = true;
  cfg.declNodes = 0;
  OutKind out = attempt(c, idxs, nidx);
  if (out == O_FAILED) {
    char *m = xstrdup(g_exmsg ? g_exmsg : "");
    clearEnvCaches(); clearTemp(); clearCaches(); forgetTemp(f);
    g_deadline = now_sec() + cfg.declTime; cfg.declNodes = 0;
    OutKind o2 = attempt(c, idxs, nidx);
    if (o2 == O_OK) {
      cfg.retried++;
      printf("    %s: failed, then checked after the caches were dropped: %.300s\n", c->name, m);
      out = O_OK;
    } else { cfg.retryFail++; out = o2; }
    free(m);
  }
  double dt = now_sec() - t0;
  g_has_deadline = false;
  if (out == O_DEFERRED) {
    if (npending == cappending) { cappending = cappending ? 2 * cappending : 64; pending = xrealloc(pending, cappending * sizeof(Pending)); }
    pending[npending].c = g_exconst; pending[npending].name = xstrdup(c->name); pending[npending].sx = c->sx; npending++;
    return;
  }
  const char *msg = out == O_FAILED ? (g_exmsg ? g_exmsg : "") : NULL;
  addResult(c->name, out, msg, dt);
  if ((out == O_OK || out == O_TRUSTED || out == O_NOPROOF) && strncmp(c->name, "ImplAux.Iota.", 13) == 0)
    tc_addEqRule(name_intern(c->name));
  if (cfg.verbose || !(out == O_OK || out == O_TRUSTED || out == O_NOPROOF) || dt > 2.0) {
    printf("    %s: ", c->name);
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

static void decl(File *f, const char *modName, Sx *sx) {
  if (sx->k != SX_L || sx->n == 0 || sx->l[0]->k != SX_A) { printf("    unknown declaration form\n"); return; }
  Sx **l = sx->l; int n = sx->n;
  DeclCtx c; memset(&c, 0, sizeof c); c.f = f; c.sx = sx; c.l = l; c.n = n;
  char kind[16]; int kn = l[0]->n < 15 ? l[0]->n : 15; memcpy(kind, l[0]->s, kn); kind[kn] = 0;
  c.kind = kind;
  if (isA(l[0], "size")) return;
  bool isI[12] = {0};
  for (int k = 0; k < n && k < 12; k++) isI[k] = l[k]->k == SX_I;
  int64_t idxs[4096]; int nidx = 0;
  bool form = false;
  if ((isA(l[0], "def") || isA(l[0], "thm") || isA(l[0], "opaque")) && n >= 2) {
    char *nm = sx_str(l[1]);
    if (cert_isDone(nm)) {
      c.name = nm; c.done = true;
      if (isA(l[0], "def") && n == 6 && isI[3] && isI[4]) { c.lps = lpsOf(l[2], &c.nlps); idxs[0] = l[3]->i; idxs[1] = l[4]->i; nidx = 2; form = true; }
      else if ((isA(l[0], "thm") || isA(l[0], "opaque")) && n == 5 && isI[3]) { c.lps = lpsOf(l[2], &c.nlps); idxs[0] = l[3]->i; nidx = 1; form = true; }
      if (!form) { printf("    unknown declaration form\n"); return; }
      run(f, modName, &c, idxs, nidx);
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
    decl(f, modName, x);
    maybeClear(f);
  }
  nready = readyHead = 0;
}

static int groupCounter = 0;
static bool initDone = false;
void load_module(const char *path, const char *modName) {
  if (!initDone) { im_init(&ctxTab, 4096); im_init(&groupOf, 1024); im_init(&groups, 1024); initDone = true; }
  FILE *in = fopen(path, "rb");
  if (!in) { free(g_exmsg); g_exmsg = xstrdup("cannot read"); throw_ex(EX_FAIL + 100); }
  fseek(in, 0, SEEK_END); long sz = ftell(in); fseek(in, 0, SEEK_SET);
  char *buf = xmalloc(sz + 1); size_t rd = fread(buf, 1, sz, in); fclose(in); buf[rd] = 0;
  src = buf; srclen = rd; pos = 0;
  File F; memset(&F, 0, sizeof F); File *f = &F;
  im_init(&f->openC, 4096);
  im_clear(&ctxTab); ctxCounter = 0;
  bool prevInd = false;
  Handler h;
  if (TRY(h)) {
    ws();
    if (peekc() == '(') pos++; else raise_fail("module file: no (");
    /* first the levels and expressions, which are only stored, and the declarations in order;
       then the declarations, the equations of implemented recursors (ImplAux.Iota.*, rules for
       whnf, see tc.c) first: each waits for what it refers to and is then checked before the
       declarations that need its rule, which the module may list earlier */
    Sx **decls = NULL; int ndecls = 0, capdecls = 0;
    for (;;) {
      ws();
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
    bool *done = xcalloc(ndecls ? ndecls : 1, sizeof(bool));
    bool *eager = xcalloc(ndecls ? ndecls : 1, sizeof(bool));
    IMap posOf; im_init(&posOf, 1024);
    for (int q = 0; q < ndecls; q++) {
      Sx *x = decls[q];
      if (x->n >= 2 && x->l[1]->k == SX_S && (isA(x->l[0], "def") || isA(x->l[0], "thm") || isA(x->l[0], "opaque") || isA(x->l[0], "axiom")))
        im_update(&posOf, (uint64_t)name_intern(sx_str(x->l[1])), (uint64_t)q);
    }
    #define PULL_EAGER() do { \
      bool found = true; \
      while (found) { \
        found = false; \
        for (int k = 0; k < npending && !found; k++) { \
          uint64_t pv, qv; \
          if (!im_find(&posOf, (uint64_t)name_intern(pending[k].name), &pv) || !eager[pv]) continue; \
          if (!im_find(&posOf, (uint64_t)pending[k].c, &qv) || done[qv]) continue; \
          done[qv] = eager[qv] = true; found = true; \
          prevInd = false; decl(f, modName, decls[qv]); maybeClear(f); drain(f, modName); \
        } \
      } \
    } while (0)
    for (int q = 0; q < ndecls; q++) {
      Sx *x = decls[q];
      /* the equations of implemented recursors, and those of the operations on Nat that the
         checker computes on literals (ImplAux.NatOp), before the declarations that use them */
      if (x->n >= 2 && isA(x->l[0], "thm") && x->l[1]->k == SX_S &&
          (strncmp(sx_str(x->l[1]), "ImplAux.Iota.", 13) == 0 || strncmp(sx_str(x->l[1]), "ImplAux.NatOp.", 14) == 0)) {
        done[q] = eager[q] = true; prevInd = false; decl(f, modName, x); maybeClear(f); drain(f, modName);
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
        decl(f, modName, x); maybeClear(f); drain(f, modName);
        continue;
      } else { prevInd = false; decl(f, modName, x); maybeClear(f); drain(f, modName); continue; }
    }
    PULL_EAGER();
    #undef PULL_EAGER
    free(done); free(eager); im_free(&posOf); free(decls);
    try_pop(&h);
  } else {
    free(buf); marena_free(); im_free(&f->openC); free(f->levels); free(f->ex); free(f->tempIdx);
    rethrow();
  }
  /* waiting declarations whose constant never came: failures, newest first */
  for (int k = npending - 1; k >= 0; k--) {
    char msg[4096]; snprintf(msg, sizeof msg, "unknown constant %s", name_str(pending[k].c));
    addResult(pending[k].name, O_FAILED, msg, 0.0);
    free(pending[k].name);
  }
  npending = 0;
  free(buf); marena_free(); im_free(&f->openC); free(f->levels); free(f->ex); free(f->tempIdx);
}
