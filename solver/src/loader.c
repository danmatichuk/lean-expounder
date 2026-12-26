#include <ctype.h>
/* Reading a module file and checking its declarations (loader.sml). */
#include "mlc.h"
#include "ndjson.h"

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
  int cgen;                    /* relevelling: the unit that made closed */
  uint8_t part;                /* relevelling: 0 not known, 1 no, 2 a partial application of a constant with levels */
  bool set;
} Expr;
/* a field over Nat or Bool: countably many values, and a stage is closed under countable unions (slam k is regular and
   uncountable), so the family over it needs no larger stage */
static bool overNat(Term *v) { Term *n = whnf(varTy(v)); return n->kind == K_CONST && (strcmp(name_str(n->x), "Nat") == 0 || strcmp(name_str(n->x), "Bool") == 0); }
static int rl_gen = 0;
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
  else if (n == 3 && isA(r[0], "dual") && r[1]->k == SX_I && r[2]->k == SX_I) { Level *a = levelAt(f, r[1]->i); l = lv_dual(a, levelAt(f, r[2]->i)); }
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
/* an application, or a variable of a let, that is there already was checked when it was made, but its height constraints
   went with the attempt (or the unit) that made it: one that gave any is checked again */
static IMap withCons; static bool withConsInit = false;
static bool hadCons(Term *t) { uint64_t v; return rl_on && withConsInit && im_find(&withCons, (uint64_t)(uintptr_t)t, &v); }
static void noteCons(Term *t, long m0) {
  if (!rl_on || rl_mark() <= m0 || t->pad) return;
  if (!withConsInit) { im_init(&withCons, 256); withConsInit = true; }
  im_update(&withCons, (uint64_t)(uintptr_t)t, 1);
}
static Term *cApp(Term *f, Term *a) {
  Term *t = lookupApp(f, a);
  if (t && !hadCons(t)) return t;
  long m0 = rl_mark();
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
  if (t) return t;
  t = mkApp(f, a);
  noteCons(t, m0);
  return t;
}
static Term *cVar(int32_t i, Term *a, Term *vo) {
  Term *t = lookupVar(i, a, vo);
  if (t && !hadCons(t)) return t;
  long m0 = rl_mark();
  sortOf(tyOf(a));
  if (vo && !subtypeT(tyOf(vo), a)) err("let value type mismatch");
  if (t) return t;
  t = mkVar(i, a, vo); noteCons(t, m0);
  return t;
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
/* relevelling: which level parameters of a constant occur outside a successor (as Sort u, which is Prop
   at zero), in its type, value and rules, or as such a parameter of a constant there. The other ones are
   used as Type u only: an argument for them may be raised also where Lean's level is zero. */
static void sl_level(Level *l, bool under, CDecl *d) {
  l = lv_lean(l);
  switch (l->kind) {
    case L_SUCC: sl_level(l->a, true, d); return;
    case L_MAX: case L_IMAX: sl_level(l->a, under, d); sl_level(l->b, under, d); return;
    case L_PARAM: if (!under) for (int q = 0; q < d->nlps; q++) if (d->lps[q] == l->p) d->sortLike[q] = 1; return;
    default: return;
  }
}
static const uint8_t *sortLikeOf(CDecl *d);
static void sl_term(Term *t, CDecl *d, IMap *seen) {
  uint64_t v;
  if (!t || im_find(seen, t->id, &v)) return;
  im_insert(seen, t->id, 1);
  if (t->kind == K_SORT) { sl_level(t->u.l, false, d); return; }
  if (t->kind == K_CONST) {
    if (t->u.ls->n == 0) return;
    CDecl *cd = lookup(t->x);
    const uint8_t *s = cd && cd != d ? sortLikeOf(cd) : NULL;
    for (int k = 0; k < t->u.ls->n; k++) {
      /* under a Type-only parameter of the callee (or of this constant itself) the argument is as under a successor */
      bool typeOnly = cd == d || (s && k < cd->nlps && !s[k]);
      sl_level(t->u.ls->l[k], typeOnly, d);
    }
    return;
  }
  if (t->kind == K_VAR) { sl_term(varTy(t), d, seen); if (varValOpt(t)) sl_term(varValOpt(t), d, seen); return; }
  if (t->kind == K_PROJ) { sl_term(t->u.pj.e, d, seen); return; }
  if (t->kind == K_LIT) return;
  sl_term(t->u.c.a, d, seen); sl_term(t->u.c.b, d, seen);
}
static const uint8_t *sortLikeOf(CDecl *d) {
  if (d->sortLike) return d->sortLike;
  d->sortLike = palloc(d->nlps ? d->nlps : 1); memset(d->sortLike, 0, d->nlps ? d->nlps : 1);
  if (d->nlps == 0) return d->sortLike;
  IMap seen; im_init(&seen, 256);
  sl_term(d->ty, d, &seen);
  if (d->kind == C_DEF) sl_term(d->value, d, &seen);
  if (d->kind == C_REC) for (int k = 0; k < d->nrules; k++) sl_term(d->rules[k].rhs, d, &seen);
  im_free(&seen);
  return d->sortLike;
}
void ld_facts(CDecl *d) { sortLikeOf(d); }
/* ---- monomorphic mode ---- */
typedef struct { int n, k; int *vals; } MonoInst;      /* n instances of k levels each */
typedef struct { int nlps; bool recLarge; int arity; } MonoInfo;   /* arity: binders + 1 of an instance's type, 0 if none is declared yet */
static IMap monoInsts, monoInfos, monoBases; static bool monoInit = false;
static int monoVals[64]; static int monoN = 0; static LSubst monoSub[64]; static int monoNsub = 0;
static int monoIndVals[64]; static int monoIndN = 0; static int monoBlockBase = -1;
bool mono_large = false; bool mono_elimSym = false; Level *mono_elim = NULL; const char *mono_recSuffix = "";
static char monoSfx[32];
int mono_base(int name) { uint64_t v; return monoInit && im_find(&monoBases, (uint64_t)name, &v) ? (int)v : name; }
static Level *numeral(int k) { Level *l = lv_zero; for (int i = 0; i < k; i++) l = lv_succ(l); return l; }
static int mangleAs(int id, const int *vals, int n, bool recLarge) {
  if (n == 0) return id;
  Str b; str_init(&b);
  int o = recLarge ? 1 : 0;
  if (n > o) {
    str_add(&b, "{");
    for (int k = o; k < n; k++) { char t[16]; snprintf(t, sizeof t, "%s%d", k > o ? "," : "", vals[k]); str_add(&b, t); }
    str_add(&b, "}");
  }
  str_add(&b, name_str(id));
  if (recLarge) { char t[16]; snprintf(t, sizeof t, "@%d", vals[0]); str_add(&b, t); }
  int r = name_intern(b.s); str_free(&b);
  uint64_t v; if (!im_find(&monoBases, (uint64_t)r, &v)) im_insert(&monoBases, (uint64_t)r, (uint64_t)id);
  return r;
}
static int mangle(int id, const int *vals, int n) {
  uint64_t v; bool large = false;
  if (im_find(&monoInfos, (uint64_t)id, &v)) large = ((MonoInfo *)(uintptr_t)v)->recLarge;
  return mangleAs(id, vals, n, large);
}
static IMap monoStyles;
static void monoLoad(void) {
  if (monoInit) return;
  monoInit = true; im_init(&monoStyles, 65536); im_init(&monoInsts, 65536); im_init(&monoInfos, 65536); im_init(&monoBases, 65536);
  const char *p = getenv("MLCHECK_MONO");
  if (!p) return;
  FILE *in = fopen(p, "rb");
  if (!in) { printf("cannot read %s\n", p); exit(1); }
  mono_on = true;
  char *line = xmalloc(1 << 16);
  /* a line: name, tab, the levels of one instance separated by commas */
  while (fgets(line, 1 << 16, in)) {
    size_t n = strlen(line);
    while (n > 0 && (line[n - 1] == '\n' || line[n - 1] == '\r')) line[--n] = 0;
    char *t = strchr(line, '\t'); if (!t) continue;
    *t++ = 0;
    int vals[64], k = 0;
    while (*t && k < 64) { vals[k++] = atoi(t); char *q = strchr(t, ','); if (!q) break; t = q + 1; }
    int id = name_intern(line); uint64_t v; MonoInst *mi;
    if (im_find(&monoInsts, (uint64_t)id, &v)) mi = (MonoInst *)(uintptr_t)v;
    else { mi = xmalloc(sizeof(MonoInst)); mi->n = 0; mi->k = k; mi->vals = NULL; im_insert(&monoInsts, (uint64_t)id, (uint64_t)(uintptr_t)mi); }
    if (mi->k != k) continue;
    mi->vals = xrealloc(mi->vals, (size_t)(mi->n + 1) * (k ? k : 1) * sizeof(int));
    memcpy(mi->vals + (size_t)mi->n * k, vals, k * sizeof(int)); mi->n++;
  }
  fclose(in);
  /* MLCHECK_MONO_STYLE=<file>: lines name, tab, one character per level parameter: 1 if the parameter
     only occurs under a successor (as in Type u). Such a parameter is small at 0 only and stays a
     parameter from 1 on; another one (Sort u) is small at 0 and 1. */
  p = getenv("MLCHECK_MONO_STYLE");
  if (p) {
    in = fopen(p, "rb");
    if (!in) { printf("cannot read %s\n", p); exit(1); }
    while (fgets(line, 1 << 16, in)) {
      size_t n = strlen(line);
      while (n > 0 && (line[n - 1] == '\n' || line[n - 1] == '\r')) line[--n] = 0;
      char *t = strchr(line, '\t'); if (!t) continue;
      *t++ = 0;
      uint64_t bits = 0;
      for (int k = 0; t[k] && k < 64; k++) if (t[k] == '1') bits |= (uint64_t)1 << k;
      if (bits) im_insert(&monoStyles, (uint64_t)name_intern(line), bits);
    }
    fclose(in);
  }
  free(line);
}
/* MLCHECK_MONO_NONZERO: only zero is substituted; every other level stays a parameter (not zero) */
static bool monoNonzero(void) { static int all = -1; if (all < 0) all = getenv("MLCHECK_MONO_NONZERO") ? 1 : 0; return all; }
static bool monoTypeStyle(int id, int k) { uint64_t v; return k < 64 && im_find(&monoStyles, (uint64_t)id, &v) && ((v >> k) & 1); }
/* a "given" module of the list: its levels are pairs (Lean's, the solved height) already (given.py), no unknowns */
bool g_given = false; static bool givenNd = false;   /* givenNd: from a level file, that has all of the module and not only what is needed */
static Term *cConst(int c, Level **ls, int n) {
  CDecl *d = declOf(c);
  if (g_given) { if (d->nlps != n) errf("wrong number of levels for %s", name_str(c)); return mkConstL(c, ls, n); }
  if (rl_on && d->nseeds > 0 && d->nlps == n + d->nseeds) {
    /* height polymorphism: an unknown for each seed parameter */
    Level **v = salloc(d->nlps * sizeof(Level *));
    const uint8_t *s = sortLikeOf(d);
    for (int k = 0; k < n; k++) v[k] = s[k] ? rl_source(ls[k]) : rl_source_max(ls[k]);
    for (int k = n; k < d->nlps; k++) v[k] = rl_fresh();
    return mkConstL(c, v, d->nlps);
  }
  if (d->nlps != n) errf("wrong number of levels for %s", name_str(c));
  if (rl_on && n > 0) {
    const uint8_t *s = sortLikeOf(d);
    for (int k = 0; k < n; k++) ls[k] = s[k] ? rl_source(ls[k]) : rl_source_max(ls[k]);
  }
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
/* relevelling: a constant with level arguments: Lean's, or only the seed parameters that were added to it */
static bool rl_levelled(const Expr *e) {
  if (e->b > 0) return true;
  if (g_given) return false;
  CDecl *d = lookup(e->a); return d && d->nseeds > 0;
}
/* relevelling: is node i a constant with levels applied to fewer arguments than its type has
   binders?  Its later arguments can ask for other heights, so such a node is not shared. */
static bool rl_partial(File *f, int i) {
  Expr *e = exprAt(f, i);
  if (e->part) return e->part == 2;
  int n = 0, j = i;
  while (exprAt(f, j)->r == RA) { n++; j = exprAt(f, j)->a; }
  Expr *h = exprAt(f, j);
  bool r = false;
  if (h->r == RC && h->b > 0 && mono_on) {
    /* the constant is declared per instance, all of the same arity */
    uint64_t iv;
    if (im_find(&monoInfos, (uint64_t)h->a, &iv) && ((MonoInfo *)(uintptr_t)iv)->arity) r = n < ((MonoInfo *)(uintptr_t)iv)->arity - 1;
    else return false;   /* not loaded yet: asked again later */
  } else if (h->r == RC && rl_levelled(h)) {
    CDecl *d = lookup(h->a);
    if (d) {
      if (!d->rlArity) { int k = 0; for (Term *t = d->ty; t->kind == K_PI; t = t->u.c.b) k++; d->rlArity = k + 1; }
      r = n < d->rlArity - 1;
    } else return false;   /* not loaded yet: asked again later */
  }
  exprAt(f, i)->part = r ? 2 : 1;
  return r;
}
/* a level of the file; in monomorphic mode at the instance being run: the parameters that are 0 or 1
   there are replaced, the others (2 or more) stay parameters */
static Level *mlevelAt(File *f, int64_t i) {
  Level *l = levelAt(f, i);
  if (!mono_on) return l;
  Level *r = monoNsub ? lv_inst(monoSub, monoNsub, l) : l;
  int k = lv_closedNat(lv_lean(r));
  return k >= 0 ? numeral(k) : lv_lean(r);
}
/* the class of a level argument: 0, 1, or 2 for anything larger */
static int monoClass(Level *l) { int k = lv_closedNat(lv_lean(l)); return k >= 0 && k <= 1 ? k : 2; }
/* MLCHECK_RL_POLYBOUND: a function over types, as "exists" is given, is not shared: a proof can take "exists X : Type, P X"
   apart at one level and give it at another */
static bool boundFun(File *f, int i) {
  static int on = -1; if (on < 0) { const char *q = getenv("MLCHECK_RL_POLYBOUND"); on = q && *q ? 1 : 0; }
  return on && exprAt(f, i)->r == RL && exprAt(f, exprAt(f, i)->a)->r == RS;
}
static Term *conv(File *f, int i, const Ctx *ctx) {
  Expr *e = exprAt(f, i);
  /* relevelling: a sort or a constant with levels gets its unknowns per reference, not per node */
  if (rl_on && (e->r == RS || (e->r == RC && rl_levelled(e)) || (e->r == RA && rl_partial(f, i)) || boundFun(f, i))) return conv1(f, i, ctx);
  if (e->loose == 0) {
    if (e->closed && (!(rl_on || mono_on) || e->cgen == rl_gen)) { if (!cfg.inProof) promote(e->closed); return e->closed; }
    Term *t = conv1(f, i, NULL);
    e = &f->ex[i];
    e->cgen = rl_gen;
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
/* With the implementations in place a proposition S is no inductive type, and a projection x.i of a proof x : S ps is
   written without one, as our exporter for .sexp files does: by the projection function, which has an implementation, if S
   has one; else by the recursor of S into Prop, if the fields up to i are proofs: S.rec ps (fun _ => T) (fun fs => fs i) x, T
   the type of field i with the projections before it in this form. NULL: it stays (its structure is data, or it has none) */
static Nd *implNd = NULL;        /* the export whose implementations are put in place */
static bool plainProj = false;   /* in a projection function that has no implementation */
extern Term *tc_unfold(Term *t), *tc_headBeta(Term *t);
static Term *implProj(int s, int i, Term *x) {
  NdDecl *d = nd_decl(implNd, "", s);
  if (plainProj || !d || d->kind != ND_IND || d->ni != 0 || d->nlist != 1) return NULL;
  CDecl *sd = declOf(s); Term *r = sd->ty; while (r->kind == K_PI) r = r->u.c.b;
  if (r->kind == K_SORT && lv_leq(lv_succ(lv_zero), r->u.l)) return NULL;
  Term *ty = tyOf(x);
  for (Term *h; (h = headOf(ty))->kind != K_CONST || h->x != s; ) { Term *w = whnfCore(ty); if (w == ty && !(w = tc_unfold(ty))) return NULL; ty = w; }
  if (!isProp(ty)) return NULL;
  size_t m = smark(); Spine sp = spine(ty); Term *res = NULL;
  /* Lean's levels of S: its seed parameters are not those of its constructor, recursor and functions. cConst writes the heights into ls */
  int nl0 = sp.h->u.ls->n - (g_given ? 0 : sd->nseeds); Level **ls = salloc((size_t)(nl0 + 1) * sizeof(Level *));
#define LS(at) for (int k_ = 0; k_ < nl0; k_++) ls[(at) + k_] = g_given ? sp.h->u.ls->l[k_] : lv_lean(sp.h->u.ls->l[k_])
#define APP(f_, a_) cApp(f_, a_)
  int fn = nd_decl(implNd, "Impl.", s) ? nd_projFn(implNd, s, i) : -1;
  if (fn >= 0) {
    if (!declOf(fn)->nseeds && !sd->nseeds) res = mkConst(fn, sp.h->u.ls); else { LS(0); res = cConst(fn, ls, nl0); }
    for (int k = 0; k < sp.n; k++) res = APP(res, sp.args[k]);
    res = APP(res, x); srelease(m); return res;
  }
  int ctor = nd_constName(implNd, d->list[0]); NdDecl *cd = nd_decl(implNd, "", ctor);
  Str b; str_init(&b); str_addf(&b, "%s.rec", name_str(s)); int rec = name_intern(b.s); str_free(&b);
  if (!cd || sp.n != d->np || i >= cd->nf) { srelease(m); return NULL; }
  CDecl *rd = declOf(rec); bool same = sd->kind == C_IND || (!declOf(ctor)->nseeds && !sd->nseeds); declOf(ctor);
  if (!same) LS(0);
  Term *t = same ? constType(ctor, sp.h->u.ls) : tyOf(cConst(ctor, ls, nl0));
  for (int k = 0; k < sp.n; k++) { t = whnf(t); if (t->kind != K_PI) { srelease(m); return NULL; } t = inst1(t->u.c.b, t->u.c.a, sp.args[k]); }
  int el = rd->nlps - (g_given ? 0 : rd->nseeds) == nl0 + 1;   /* a level for the motive */
  Term **fs = salloc((size_t)cd->nf * sizeof(Term *)); Term *u = t;
  for (int k = 0; k < cd->nf; k++) { u = whnf(u); if (u->kind != K_PI) { srelease(m); return NULL; } fs[k] = u->u.c.a; u = u->u.c.b; }
  for (int j = 0; j <= i; j++) {
    t = whnf(t); Term *v = t->u.c.a, *T = varTy(v);
    if (!isProp(T)) { srelease(m); return NULL; }
    int32_t id = T->fvs && T->fvs->n ? T->fvs->v[T->fvs->n - 1] + 1 : 1;
    while (fvs_member(id, ty->fvs)) id++;   /* nor free in its own type, as in src/loader.c */
    Term *mot = mkLam(mkVar(id, ty, NULL), T), *min = fs[j];
    /* the types of its binders with their heads reduced, those of the motives as they are: as Lean's mkLambdaFVars does */
    for (int k = cd->nf - 1; k >= 0; k--) { Term *S = tc_headBeta(varTy(fs[k])), *w = S == varTy(fs[k]) ? fs[k] : mkVar(varId(fs[k]), S, NULL); min = mkLam(w, w == fs[k] ? min : inst1(min, fs[k], w)); }
    if (el) ls[0] = lv_zero;
    LS(el); res = cConst(rec, ls, nl0 + el); for (int k = 0; k < sp.n; k++) res = APP(res, sp.args[k]);
    res = APP(APP(APP(res, mot), min), x);
    t = inst1(t->u.c.b, v, res);
  }
#undef APP
#undef LS
  srelease(m); return res;
}
static Term *conv1(File *f, int i, const Ctx *ctx) {
  Expr e = *exprAt(f, i);
  tick();
  switch (e.r) {
    case RB: { const Ctx *c = ctx; for (int k = 0; k < e.a; k++) { if (!c) raise_subscript(); c = c->tail; } if (!c) raise_subscript(); return c->v; }
    case RS: return mkSort(g_given ? levelAt(f, e.a) : rl_source(mlevelAt(f, e.a)));
    case RC: {
      size_t m = smark();
      Level **ls = salloc((e.b ? e.b : 1) * sizeof(Level *));
      for (int k = 0; k < e.b; k++) ls[k] = mlevelAt(f, e.lv[k]);
      if (mono_on && e.b > 0) {
        int vals[64]; if (e.b > 64) raise_fail("too many levels");
        int nl = 0;
        for (int k = 0; k < e.b; k++) { vals[k] = monoClass(ls[k]); if (vals[k] == 1 && monoTypeStyle(e.a, k)) vals[k] = 2; if (monoNonzero() && (vals[k] == 1 || monoTypeStyle(e.a, k))) vals[k] = 2; if (vals[k] == 2) ls[nl++] = ls[k]; }
        Term *r = cConst(mangle(e.a, vals, e.b), ls, nl);
        srelease(m); return r;
      }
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
    case RJ: { Term *x = conv(f, e.c, ctx); if (implNd) { Term *r = implProj(e.a, e.b, x); if (r) return r; } return cProj(e.a, e.b, x); }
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

/* relevelling: the declarations of the current unit (a declaration, or an inductive type with its
   constructors and recursors); solved and patched together */
static CDecl **rlAdded = NULL; static int nrlAdded = 0, caprlAdded = 0;
static bool rlGroup = false, rlPrevInd = false, rlSeenRec = false;
static long rlUnits = 0, rlBadUnits = 0, rlProofBad = 0;

/* MLCHECK_RL_OUT=<dir>: each module written again (<dir>/<file name>), its declarations with the solved
   heights as their levels, in the format of the export: the input of a checker that has the stage rules.
   A unit whose heights are not solved, and a theorem whose proof was not checked, is left out. */
static const char *expDir = NULL; static FILE *expOut = NULL;
static IMap expLvM, expClosed, expOpenM, expVar; static bool expInit = false;
static long expNL = 0, expNE = 0, expWritten = 0, expSkipped = 0;
static const char *expCurKind = "";
typedef struct { CDecl *d; int name; int kind; Term *value; } ExpPend;
static ExpPend *expPend = NULL; static int nexpPend = 0, capexpPend = 0;
#define EXP_ABSENT UINT64_MAX
static int expKindOf(const char *k) {
  return strcmp(k, "axiom") == 0 ? C_AX : strcmp(k, "def") == 0 ? C_DEF : strcmp(k, "thm") == 0 ? C_THM : strcmp(k, "opaque") == 0 ? C_OPQ :
         strcmp(k, "ind") == 0 ? C_IND : strcmp(k, "ctor") == 0 ? C_CTOR : strcmp(k, "rec") == 0 ? C_REC : strcmp(k, "quot") == 0 ? C_QUOT : -1;
}
static void expNote(const char *name, CDecl *d) {
  if (!expDir || !rl_on || g_given) return;
  if (nexpPend == capexpPend) { capexpPend = capexpPend ? 2 * capexpPend : 16; expPend = xrealloc(expPend, capexpPend * sizeof(ExpPend)); }
  ExpPend *p = &expPend[nexpPend++];
  p->d = d; p->name = name_intern(name); p->kind = expKindOf(expCurKind); p->value = NULL;
}
static void expValue(const char *name, Term *value) {
  if (!expDir || !rl_on) return;
  int c = name_intern(name);
  for (int i = nexpPend - 1; i >= 0; i--) if (expPend[i].name == c) { expPend[i].value = value; return; }
}
static void expFileOpen(const char *path) {
  if (!expDir || !rl_on || g_given) return;
  if (!expInit) { im_init(&expLvM, 1024); im_init(&expClosed, 65536); im_init(&expOpenM, 65536); im_init(&expVar, 1024); expInit = true; }
  im_clear(&expLvM); im_clear(&expClosed); im_clear(&expOpenM); im_clear(&expVar); expNL = expNE = 0;
  const char *b = path; for (const char *q = path; *q; q++) if (*q == '/' || *q == '\\') b = q + 1;
  char out[4096]; const char *h = nd_isPath(path) ? strrchr(path, '#') : NULL;   /* a module of an export: <module>.sexp */
  if (h) snprintf(out, sizeof out, "%s/%s.sexp", expDir, h + 1); else snprintf(out, sizeof out, "%s/%s", expDir, b);
  expOut = fopen(out, "wb");
  if (!expOut) { printf("  MLCHECK_RL_OUT: cannot write %s\n", out); return; }
  fputs("(\n", expOut);
}
static void expFileClose(void) {
  if (!expOut) return;
  fputs(")\n", expOut); fclose(expOut); expOut = NULL;
}
static long expLevel(Level *l) {
  uint64_t v;
  if (im_find(&expLvM, (uint64_t)l->id, &v)) return (long)v;
  long a = -1, b = -1;
  switch (l->kind) {
    case L_SUCC: a = expLevel(l->a); break;
    case L_MAX: case L_IMAX: a = expLevel(l->a); b = expLevel(l->b); break;
    case L_DUAL: raise_fail("export: a pair inside a height");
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
static long expLv(Level *l) { if (!rl_on) return expLevel(l); return expLevel(lv_simp(l->kind == L_DUAL ? l->b : l)); }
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
/* the declarations of a module that the last attempt left out: printed at its end */
static int *leftName = NULL; static int nleft = 0, capLeft = 0;
static void leftNote(int name, bool out) {
  for (int k = 0; k < nleft; k++) if (leftName[k] == name) { if (!out) leftName[k] = leftName[--nleft]; return; }
  if (!out) return;
  if (nleft == capLeft) { capLeft = capLeft ? 2 * capLeft : 16; leftName = xrealloc(leftName, capLeft * sizeof(int)); }
  leftName[nleft++] = name;
}
static void expFlush(bool ok) {
  if (!expDir || !rl_on) return;
  static const char *kinds[] = {"axiom", "def", "thm", "opaque", "ind", "ctor", "rec", "quot"};
  for (int q = 0; q < nexpPend; q++) {
    ExpPend *p = &expPend[q]; CDecl *d = p->d;
    if (!ok || !expOut || p->kind != d->kind || ((p->kind == C_THM || p->kind == C_OPQ) && !p->value)) { expSkipped++; leftNote(p->name, true); continue; }
    im_clear(&expOpenM);
    long ty = expTerm(d->ty, 0), val = -1, *rhs = NULL;
    if (p->kind == C_DEF) val = expTerm(d->value, 0);
    if (p->kind == C_THM || p->kind == C_OPQ) val = expTerm(instLevels(rl_sentinel, 1, p->value), 0);
    if (p->kind == C_REC) { rhs = xmalloc((d->nrules ? d->nrules : 1) * sizeof(long)); for (int k = 0; k < d->nrules; k++) rhs[k] = expTerm(d->rules[k].rhs, 0); }
    fprintf(expOut, "(%s \"%s\" (", kinds[p->kind], name_str(p->name));
    for (int k = 0; k < d->nlps; k++) fprintf(expOut, k ? " \"%s\"" : "\"%s\"", name_str(d->lps[k]));
    fprintf(expOut, ") %ld", ty);
    switch (p->kind) {
      case C_DEF:
        if (d->height == abbrevHeight) fprintf(expOut, " %ld abbrev", val);
        else if (d->height == 0) fprintf(expOut, " %ld opaque", val);
        else fprintf(expOut, " %ld %d", val, d->height - 1);
        break;
      case C_THM: case C_OPQ: fprintf(expOut, " %ld", val); break;
      case C_IND:
        fprintf(expOut, " %d %d (", d->np, d->ni);
        for (int k = 0; k < d->nctors; k++) fprintf(expOut, k ? " \"%s\"" : "\"%s\"", name_str(d->ctors[k]));
        fprintf(expOut, ") %d", d->isRec ? 1 : 0);
        break;
      case C_CTOR: fprintf(expOut, " \"%s\" %d %d", name_str(d->ind), d->np, d->nf); break;
      case C_REC:
        fprintf(expOut, " %d %d %d %d %d (", d->np, d->ni, d->nmot, d->nmin, d->k ? 1 : 0);
        for (int k = 0; k < d->nrules; k++) fprintf(expOut, k ? " (\"%s\" %d %ld)" : "(\"%s\" %d %ld)", name_str(d->rules[k].ctor), d->rules[k].nf, rhs[k]);
        fputs(")", expOut); free(rhs);
        break;
      default: break;
    }
    fprintf(expOut, ")\n(size \"%s\" 1 1)\n", name_str(p->name));
    expWritten++; if (nleft) leftNote(p->name, false);
  }
  nexpPend = 0;
}
/* relevelling: the certificates of a unit's declarations wait until its heights are solved */
typedef struct { const char *name, *kind; int *lps; int nlps; Term *t, *value; int roots[3]; int nroots; } CertPend;
static CertPend *certPend = NULL; static int ncertPend = 0, capCertPend = 0;
static void certDefer(const char *name, const char *kind, int *lps, int nlps, Term *t, Term *value, const int *roots, int nroots) {
  if (ncertPend == capCertPend) { capCertPend = capCertPend ? 2 * capCertPend : 16; certPend = xrealloc(certPend, capCertPend * sizeof(CertPend)); }
  CertPend *p = &certPend[ncertPend++];
  p->name = name; p->kind = kind; p->lps = lps; p->nlps = nlps; p->t = t; p->value = value; p->nroots = nroots;
  for (int k = 0; k < nroots; k++) p->roots[k] = roots[k];
}
static void certFlush(bool ok) {
  for (int i = 0; i < ncertPend; i++) {
    CertPend *p = &certPend[i];
    if (ok) cert_decl(p->name, p->kind, p->lps, p->nlps, p->t, p->value, p->roots, p->nroots);
    else printf("    %s: no certificate (heights not solved)\n", p->name);
  }
  ncertPend = 0;
}
static long rlStmtMark = -1;   /* a theorem: the constraints of its statement come first, up to here */
static char rlFirst[256];
/* MLCHECK_RL_LIFT=<file>: lines "<name or prefix.*> [binder ...] [constant ...]" (binders from 0,
   the conclusion has the number after the last; none: all binders; the first level of the constants named is raised too; the word only: nothing but those; <binder>:<n>: the sort that
   binder, or what it maps to, is in: n above Lean's, also Type without a level;
   value: in the value of a definition too; deep:<n>: the binders inside are over types n above Lean's Type; big: only those over Type 1 and higher,
   ex: only those of an exists, pi: only those of a for all; end: in the conclusion, after the binders of the type): in the types of
   these binders of the declaration's own type the sorts Type u and the structures that grow with the stage are at
   least one stage above u. For a definition that builds something of size u from u many pieces (a colimit): the
   pieces, and the result, are then one stage above the index. Same meaning as in Lean, another choice of heights. */
bool tc_monoTy(CDecl *d);
typedef struct { char *nm; int n, k[16], up[16], nc, c[4], deep; bool pre, only, val, big, ex, pi, end; } LiftE;
static LiftE *liftCur = NULL;
static LiftE *lifts = NULL; static int nlifts = -1; static long liftedN = 0;
static void liftInit(void) {
  nlifts = 0; const char *p = getenv("MLCHECK_RL_LIFT"); if (!p) return;
  FILE *fp = fopen(p, "rb"); if (!fp) fatal("MLCHECK_RL_LIFT: no such file");
  char ln[1024];
  while (fgets(ln, sizeof ln, fp)) {
    char *t = strtok(ln, " \t\r\n"); if (!t || t[0] == '#') continue;
    lifts = xrealloc(lifts, (nlifts + 1) * sizeof(LiftE)); LiftE *e = &lifts[nlifts++];
    e->n = e->nc = e->deep = 0; e->only = e->val = e->big = e->ex = e->pi = e->end = false; size_t l = strlen(t); e->pre = l > 2 && strcmp(t + l - 2, ".*") == 0; if (e->pre) t[l - 1] = 0;
    e->nm = xstrdup(t);
    while ((t = strtok(NULL, " \t\r\n")) && e->n < 16) if (isdigit((unsigned char)*t)) { char *q = strchr(t, ':'); e->up[e->n] = q ? atoi(q + 1) : 0; e->k[e->n++] = atoi(t); } else if (strcmp(t, "only") == 0) e->only = true; else if (strcmp(t, "value") == 0) e->val = true; else if (strcmp(t, "big") == 0) e->big = true; else if (strcmp(t, "ex") == 0) e->ex = true; else if (strcmp(t, "pi") == 0) e->pi = true; else if (strcmp(t, "end") == 0) e->end = true; else if (strncmp(t, "deep:", 5) == 0) e->deep = atoi(t + 5); else if (e->nc < 4) e->c[e->nc++] = name_intern(t);
  }
  fclose(fp);
}
static void liftLevel(Level *l, bool sort) {
  if (l->kind != L_DUAL || !lv_lean(l)->hp) return;
  if (sort && lv_lean(l)->kind != L_SUCC) return;
  rl_log(1, lv_mk(L_SUCC, lv_lean(l), NULL, 0), lv_hgt(l));
}
/* the sort of a type argument (E : Type) or of a family of them (E : I -> Type) */
static Level *typeBinder(Term *a) {
  if (a->kind == K_VAR) a = varTy(a);
  while (a->kind == K_PI) a = a->u.c.b;
  return a->kind == K_SORT && a->u.l->kind == L_DUAL && lv_lean(a->u.l)->kind == L_SUCC ? a->u.l : NULL;
}
static Level *lv_up(Level *l, int n) { while (n-- > 0) l = lv_mk(L_SUCC, l, NULL, 0); return l; }
static bool liftIn = false;   /* in a value: the types of the binders too */
static void liftTerm(Term *t, IMap *seen) {
  uint64_t v; if (!t || !t->pad || im_find(seen, t->id, &v)) return;
  im_insert(seen, t->id, 1);
  switch (t->kind) {
    case K_SORT: if (!liftCur->only) liftLevel(t->u.l, true); return;
    case K_CONST: { CDecl *d = lookup(t->x);
      for (int q = 0; q < liftCur->nc; q++) if (liftCur->c[q] == t->x && t->u.ls->n) { liftLevel(t->u.ls->l[0], false); return; }
      if (liftCur->only) return;
      if (d && d->nlps == t->u.ls->n && tc_monoTy(d)) for (int k = 0; k < t->u.ls->n; k++) if (d->mono[k] && !(d->cumState == 2 && k < d->cumN && d->cum[k])) liftLevel(t->u.ls->l[k], false);
      return; }
    case K_VAR: case K_LIT: return;   /* the types of other binders are listed on their own */
    case K_PROJ: liftTerm(t->u.pj.e, seen); return;
    default: liftTerm(liftIn && t->u.c.a->kind == K_VAR ? varTy(t->u.c.a) : t->u.c.a, seen); liftTerm(t->u.c.b, seen); return;
  }
}
/* deep:<n>: the binders in t that are over a type without a level (Type, or a family of them) */
static void liftDeep(Term *t, IMap *seen) {
  uint64_t v; if (!t || !t->pad || im_find(seen, t->id, &v)) return;
  im_insert(seen, t->id, 1);
  switch (t->kind) {
    case K_SORT: case K_CONST: case K_VAR: case K_LIT: return;
    case K_PROJ: liftDeep(t->u.pj.e, seen); return;
    case K_APP: liftDeep(t->u.c.a, seen); liftDeep(t->u.c.b, seen); return;
    default: { Level *l = typeBinder(t->u.c.a); if (l && !lv_lean(l)->hp) { if ((!liftCur->big || lv_lean(l)->a->kind == L_SUCC) && !(liftCur->ex && t->kind == K_PI) && !(liftCur->pi && t->kind == K_LAM)) rl_log(1, lv_up(lv_lean(l), liftCur->deep), lv_hgt(l)); } else liftDeep(varTy(t->u.c.a), seen); liftDeep(t->u.c.b, seen); return; }
  }
}
static void liftDecl(const char *nm, Term *ty) {
  if (nlifts < 0) liftInit();
  for (int i = 0; i < nlifts; i++) {
    LiftE *e = &lifts[i]; if (e->pre ? strncmp(nm, e->nm, strlen(e->nm)) != 0 : strcmp(nm, e->nm) != 0) continue;
    liftedN++; int b = 0; IMap seen; im_init(&seen, 64);
    liftCur = e;
    for (Term *t = ty; ; t = t->u.c.b, b++) {
      bool in = e->n == 0 && t->kind == K_PI && !e->end; for (int q = 0; q < e->n; q++) if (e->k[q] == b) in = true;
      int up = 0; for (int q = 0; q < e->n; q++) if (e->k[q] == b) up = e->up[q];
      if (up) { Level *l = typeBinder(t->kind == K_PI ? t->u.c.a : t); if (l) rl_log(1, lv_up(lv_lean(l), up), lv_hgt(l)); if (t->kind != K_PI) break; continue; }
      if (t->kind != K_PI) { if (e->end && e->deep) { IMap s2; im_init(&s2, 64); liftDeep(t, &s2); im_free(&s2); } else if (in) liftTerm(t, &seen); break; }
      if (in) { Term *a = t->u.c.a; a = a->kind == K_VAR ? varTy(a) : a; if (e->deep) { IMap s2; im_init(&s2, 64); liftDeep(a, &s2); im_free(&s2); } else liftTerm(a, &seen); }
    }
    im_free(&seen); if (!(i + 1 < nlifts && strcmp(lifts[i + 1].nm, e->nm) == 0)) return;
  }
}
static void liftValue(const char *nm, Term *v) {
  if (nlifts < 0) liftInit();
  for (int i = 0; i < nlifts; i++) if (lifts[i].val && !lifts[i].pre && strcmp(nm, lifts[i].nm) == 0) { IMap seen; im_init(&seen, 64); liftCur = &lifts[i]; liftIn = true; if (liftCur->deep) liftDeep(v, &seen); else liftTerm(v, &seen); liftIn = false; im_free(&seen); }
}
/* MLCHECK_RL_SKIP=<name>,...: theorems whose proofs are not looked at (would another proof of them help?) */
static bool proofSkipped(const char *nm) {
  static const char *e; static int i = 0; if (!i) { i = 1; e = getenv("MLCHECK_RL_SKIP"); }
  if (!e) return false;
  size_t fl = strlen(nm);
  for (const char *q = e; *q; ) { size_t l = strcspn(q, ","); if (l == fl && strncmp(q, nm, l) == 0) return true; q += l; if (*q == ',') q++; }
  return false;
}
static void rl_note(CDecl *d) {
  if (!rl_on) return;
  if (nrlAdded == caprlAdded) { caprlAdded = caprlAdded ? 2 * caprlAdded : 64; rlAdded = xrealloc(rlAdded, caprlAdded * sizeof(CDecl *)); }
  rlAdded[nrlAdded++] = d;
}
static Term *rl_patch(Term *t) { if (!t) return t; Term *r = instLevels(rl_sentinel, 1, t); promote(r); return r; }
/* widening: the least solution can leave a type variable's sort below what the other sorts of the
   signature allow (alpha : Type u beside m : Type (u+1) -> Type v); a caller whose own alpha is at
   the larger sort then has no instance.  Binder sorts are raised to the other sorts of the
   signature, where that changes nothing else in it. */
typedef struct { IMap seen; uint8_t *mark; Level **sorts; int nsorts, capsorts; } WCtx;
static void w_go(WCtx *w, Term *t) {
  uint64_t r;
  if (im_find(&w->seen, t->id, &r)) return;
  im_insert(&w->seen, t->id, 1);
  switch (t->kind) {
    case K_SORT:
      rl_mark_unknowns(t->u.l, w->mark);
      if (t->u.l->kind == L_DUAL) {
        if (w->nsorts == w->capsorts) { int nc = w->capsorts ? 2 * w->capsorts : 8; Level **nv = salloc(nc * sizeof(Level *)); if (w->nsorts) memcpy(nv, w->sorts, w->nsorts * sizeof(Level *)); w->sorts = nv; w->capsorts = nc; }
        w->sorts[w->nsorts++] = t->u.l;
      }
      return;
    case K_CONST: for (int i = 0; i < t->u.ls->n; i++) rl_mark_unknowns(t->u.ls->l[i], w->mark); return;
    case K_VAR: w_go(w, t->u.c.a); if (t->u.c.b) w_go(w, t->u.c.b); return;
    case K_APP: case K_LAM: case K_PI: case K_LET: w_go(w, t->u.c.a); w_go(w, t->u.c.b); return;
    case K_PROJ: w_go(w, t->u.pj.e); return;
    default: return;
  }
}
static long rlWidened = 0;
/* a level parameter of a type former is plain if it occurs only in the sorts of type arguments
   (eps : Type u) and of the result: Except.{u,v}, List.{u}; not the u of ExceptT, which is also
   the domain of m.  Only such level arguments are widened. */
static void pl_level(Level *l, CDecl *d, uint8_t *mask) {
  l = lv_lean(l);
  switch (l->kind) {
    case L_SUCC: pl_level(l->a, d, mask); return;
    case L_MAX: case L_IMAX: pl_level(l->a, d, mask); pl_level(l->b, d, mask); return;
    case L_PARAM: for (int k = 0; k < d->nlps; k++) if (d->lps[k] == l->p) mask[k] = 0; return;
    default: return;
  }
}
static void pl_term(Term *t, CDecl *d, uint8_t *mask, IMap *seen) {
  uint64_t r;
  if (im_find(seen, t->id, &r)) return;
  im_insert(seen, t->id, 1);
  switch (t->kind) {
    case K_SORT: pl_level(t->u.l, d, mask); return;
    case K_CONST: for (int i = 0; i < t->u.ls->n; i++) pl_level(t->u.ls->l[i], d, mask); return;
    case K_VAR: pl_term(t->u.c.a, d, mask, seen); if (t->u.c.b) pl_term(t->u.c.b, d, mask, seen); return;
    case K_APP: case K_LAM: case K_PI: case K_LET: pl_term(t->u.c.a, d, mask, seen); pl_term(t->u.c.b, d, mask, seen); return;
    case K_PROJ: pl_term(t->u.pj.e, d, mask, seen); return;
    default: return;
  }
}
static const uint8_t *plainOf(CDecl *d) {
  if (d->plain) return d->plain;
  int n = d->nlps ? d->nlps : 1;
  d->plain = palloc(n); memset(d->plain, 1, n);
  IMap seen; im_init(&seen, 64);
  Term *t = d->ty;
  for (; t->kind == K_PI; t = t->u.c.b) {
    Term *a = t->u.c.a; if (a->kind == K_VAR) a = a->u.c.a;
    if (a->kind != K_SORT) pl_term(a, d, d->plain, &seen);
  }
  if (t->kind != K_SORT) memset(d->plain, 0, n);   /* not a type former */
  im_free(&seen);
  return d->plain;
}
/* the unknowns of a signature that widening may raise: those of the types that meet a type
   constructor variable m, as its argument (m beta, m (Except eps alpha)) or beside it
   (ReaderT rho m alpha): xs the plain level arguments of type formers there, bs the sorts of the
   type variables there */
typedef struct { IMap seen; int *xs; int n, cap; int *bs; int nb, capb; int32_t *ms; int nms; int *vs; int nv, capv; } ACtx;
static void a_push(int **v, int *n, int *cap, int x) {
  if (*n == *cap) { int nc = *cap ? 2 * *cap : 16; int *nv = salloc(nc * sizeof(int)); if (*n) memcpy(nv, *v, *n * sizeof(int)); *v = nv; *cap = nc; }
  (*v)[(*n)++] = x;
}
static bool a_isM(ACtx *w, Term *t) {
  if (t->kind != K_VAR) return false;
  for (int i = 0; i < w->nms; i++) if (w->ms[i] == t->x) return true;
  return false;
}
static void a_go(ACtx *w, Term *t, bool inside) {
  uint64_t r, key = ((uint64_t)t->id << 1) | (inside ? 1 : 0);
  if (im_find(&w->seen, key, &r)) return;
  im_insert(&w->seen, key, 1);
  switch (t->kind) {
    case K_CONST: {
      if (!inside || t->u.ls->n == 0) return;
      CDecl *d = lookup(t->x);
      if (!d || d->nlps != t->u.ls->n) return;
      const uint8_t *pl = plainOf(d);
      for (int i = 0; i < t->u.ls->n; i++) {
        if (!pl[i]) continue;
        int x = rl_arg_unknown(t->u.ls->l[i]);
        if (x >= 0) a_push(&w->xs, &w->n, &w->cap, x);
      }
      return;
    }
    case K_VAR: {
      Term *a = t->u.c.a;
      if (inside && a->kind == K_SORT) {
        int x = rl_binder_unknown(a->u.l); if (x >= 0) a_push(&w->bs, &w->nb, &w->capb, x);
        a_push(&w->vs, &w->nv, &w->capv, (int)t->x);
      }
      a_go(w, a, false); if (t->u.c.b) a_go(w, t->u.c.b, false); return;
    }
    case K_APP: {
      Spine sp = spine(t);
      bool rel = a_isM(w, sp.h);
      /* beside m: only in the application of a type former (ReaderT rho m alpha), not of a
         function (List.foldlM m ... alpha) */
      if (!rel && sp.h->kind == K_CONST) {
        CDecl *hd = lookup(sp.h->x);
        Term *e = hd ? hd->ty : NULL;
        while (e && e->kind == K_PI) e = e->u.c.b;
        if (e && e->kind == K_SORT) for (int i = 0; i < sp.n && !rel; i++) rel = a_isM(w, sp.args[i]);
        /* a function applied to m: the arguments that meet m in the function's own signature
           (Pure.pure f inst alpha a: alpha) */
        if (!rel && hd && hd->meets) {
          bool hasM = false;
          for (int i = 0; i < sp.n && !hasM; i++) hasM = a_isM(w, sp.args[i]);
          if (hasM) {
            a_go(w, sp.h, inside);
            for (int i = 0; i < sp.n; i++) a_go(w, sp.args[i], inside || (i < hd->nmeets && hd->meets[i]));
            return;
          }
        }
      }
      a_go(w, sp.h, inside);
      for (int i = 0; i < sp.n; i++) a_go(w, sp.args[i], inside || rel);
      return;
    }
    case K_PI: case K_LAM: case K_LET: a_go(w, t->u.c.a, inside); a_go(w, t->u.c.b, inside); return;
    case K_PROJ: a_go(w, t->u.pj.e, inside); return;
    default: return;
  }
}
static void w_report(int x, Level *c, bool ok, const char *what) {
  if (ok) rlWidened++;
  if (getenv("MLCHECK_RL_WDEBUG")) { Str b; str_init(&b); lv_toString(&b, c); printf("      [widen %s] %s unknown %d to %s: %s\n", rlFirst, what, x, b.s, ok ? "yes" : "no"); str_free(&b); }
}
static void rl_widen(CDecl *d, Term *ty) {
  int nu = rl_nunknowns();
  if (!ty) return;
  if (nu == 0) nu = 1;
  size_t m = smark();
  /* candidates: the domain sorts of the type constructor variables (m : Type a -> Type b);
     the unknowns of those binders keep their values */
  Level **cs = NULL; int ncs = 0, capcs = 0;
  int32_t *ms = NULL; int nms = 0, capms = 0;
  WCtx w; im_init_s(&w.seen, 64); w.mark = salloc(nu); memset(w.mark, 0, nu); w.sorts = NULL; w.nsorts = w.capsorts = 0;
  for (Term *t = ty; t->kind == K_PI; t = t->u.c.b) {
    Term *a = t->u.c.a; if (a->kind == K_VAR) a = a->u.c.a;
    if (a->kind != K_PI) continue;
    { Term *e = a; while (e->kind == K_PI) e = e->u.c.b; if (e->kind != K_SORT) continue; }   /* a type constructor: its result is a sort */
    bool any = false;
    for (Term *q = a; q->kind == K_PI; q = q->u.c.b) {
      Term *d = q->u.c.a; if (d->kind == K_VAR) d = d->u.c.a;
      if (d->kind != K_SORT || d->u.l->kind != L_DUAL) continue;
      if (ncs == capcs) { int nc = capcs ? 2 * capcs : 8; Level **nv = salloc(nc * sizeof(Level *)); if (ncs) memcpy(nv, cs, ncs * sizeof(Level *)); cs = nv; capcs = nc; }
      cs[ncs++] = d->u.l; any = true;
    }
    if (any) {
      w_go(&w, a);
      if (t->u.c.a->kind == K_VAR) {
        if (nms == capms) { int nc = capms ? 2 * capms : 4; int32_t *nv = salloc(nc * sizeof(int32_t)); if (nms) memcpy(nv, ms, nms * sizeof(int32_t)); ms = nv; capms = nc; }
        ms[nms++] = t->u.c.a->x;
      }
    }
  }
  if (getenv("MLCHECK_RL_WDEBUG")) printf("      [widen? %s] candidates %d\n", rlFirst, ncs);
  if (ncs) {
    Level **cand = salloc(ncs * sizeof(Level *));
    for (int i = 0; i < ncs; i++) cand[i] = rl_solved(cs[i]);
    ACtx ac; im_init_s(&ac.seen, 64); ac.xs = NULL; ac.n = ac.cap = 0; ac.bs = NULL; ac.nb = ac.capb = 0; ac.ms = ms; ac.nms = nms; ac.vs = NULL; ac.nv = ac.capv = 0;
    a_go(&ac, ty, false);
    if (d && !d->meets && ac.nv) {
      int k = 0; for (Term *t = ty; t->kind == K_PI; t = t->u.c.b) k++;
      d->meets = palloc(k ? k : 1); memset(d->meets, 0, k ? k : 1); d->nmeets = k;
      int i = 0;
      for (Term *t = ty; t->kind == K_PI; t = t->u.c.b, i++)
        if (t->u.c.a->kind == K_VAR) for (int j = 0; j < ac.nv; j++) if (ac.vs[j] == (int)t->u.c.a->x) { d->meets[i] = 1; break; }
    }
    for (int j = 0; j < ac.nb; j++) {
      int x = ac.bs[j];
      if (w.mark[x]) continue;
      for (int i = 0; i < ncs; i++) w_report(x, cand[i], rl_try_raise(x, cand[i], w.mark, false), "binder");
    }
    for (int j = 0; j < ac.n; j++) {
      int x = ac.xs[j];
      if (w.mark[x]) continue;
      for (int i = 0; i < ncs; i++) w_report(x, cand[i], rl_try_raise(x, cand[i], w.mark, true), "level");
    }
  }
  srelease(m);
}
/* MLCHECK_RL_WIDETYPE=<prefixes>: in these declarations the type arguments without a level (E : Type) go up two
   stages, or one, where the constraints allow it: they are used at types that sit higher in the model (a space of
   functions). The levels of the structures MLCHECK_RL_WIDEKEEP=<names> keep their values */
/* a name in a list of prefixes (whole: of names); -<prefix>: not these */
static bool inList(const char *e, const char *nm, bool whole) {
  if (e && strchr(e, '-')) for (const char *q = e; *q; ) { size_t l = strcspn(q, ","); if (*q == '-' && (q[l - 1] == '=' ? strncmp(q + 1, nm, l - 2) == 0 && nm[l - 2] == 0 : strncmp(q + 1, nm, l - 1) == 0)) return false; q += l; if (*q == ',') q++; }
  for (const char *q = e; q && *q; ) { size_t l = strcspn(q, ","); if (l && strncmp(q, nm, l) == 0 && (!whole || nm[l] == 0)) return true; q += l; if (*q == ',') q++; }
  return false;
}
static void wideKeep(Term *t, const char *e, uint8_t *mark, IMap *seen) {
  uint64_t v; if (!t || im_find(seen, t->id, &v)) return;
  im_insert(seen, t->id, 1);
  switch (t->kind) {
    case K_CONST: if (inList(e, name_str(t->x), true)) for (int k = 0; k < t->u.ls->n; k++) rl_mark_unknowns(t->u.ls->l[k], mark); return;
    case K_VAR: case K_LIT: case K_SORT: return;
    case K_PROJ: wideKeep(t->u.pj.e, e, mark, seen); return;
    default: { Term *a = t->u.c.a;
      /* a type that is said to exist is not to go up with the others: whoever takes it out gets its level */
      if (t->kind == K_LAM && !strstr(rlFirst, "._unary")) { Level *l = typeBinder(a); if (l) rl_mark_unknowns(l, mark); }
      wideKeep(a->kind == K_VAR ? varTy(a) : a, e, mark, seen); wideKeep(t->u.c.b, e, mark, seen); return; }
  }
}
static void wideDeep(Term *t, uint8_t *mark, IMap *seen);
/* MLCHECK_RL_WIDENOT=<name>:<k>,...: not the k-th binder (from 0) of this declaration, where a proof needs it at the
   level of its own type; <prefix>:*: none of theirs */
static bool wideNot(int bi) {
  for (const char *q = getenv("MLCHECK_RL_WIDENOT"); q && *q; ) {
    size_t l = strcspn(q, ":"); if (q[l] != ':') break;
    if (strncmp(q, rlFirst, l) == 0 && (q[l + 1] == '*' || (rlFirst[l] == 0 && atoi(q + l + 1) == bi))) return true;
    q += l; q += strcspn(q, ","); if (*q == ',') q++;
  }
  return false;
}
static void rl_wideType(CDecl *d) {
  const char *e = getenv("MLCHECK_RL_WIDETYPE"); if (!e || !d->ty || !inList(e, rlFirst, false)) return;
  int nu = rl_nunknowns(); if (nu == 0) return;
  size_t m = smark();
  uint8_t *mark = salloc(nu); memset(mark, 0, nu); IMap seen; im_init_s(&seen, 64);
  wideKeep(d->ty, getenv("MLCHECK_RL_WIDEKEEP"), mark, &seen);
  /* not a structure's fields that are types: whoever takes the field out gets its level */
  int bi = 0;
  for (Term *t = d->ty; t->kind == K_PI; t = t->u.c.b, bi++) {
    if (d->kind == C_CTOR && bi >= d->np) break;
    /* a recursion over several arguments: they are packed in one, their types are in its pairs */
    if (strstr(rlFirst, "._unary") && !typeBinder(t->u.c.a)) { Term *a = t->u.c.a; IMap s2; im_init(&s2, 64); wideDeep(a->kind == K_VAR ? varTy(a) : a, mark, &s2); im_free(&s2); continue; }
    Level *l = typeBinder(t->u.c.a); int x = l && !lv_lean(l)->hp ? rl_binder_unknown(l) : -1;
    if (x < 0 || mark[x] || rl_seeded(x) || wideNot(bi)) continue;   /* a seed is free as it is: a raise would only put a floor under it */
    /* MLCHECK_RL_WIDEONE=<prefix>,...: by one level at most, where declarations meet in one proof */
    for (int up = inList(getenv("MLCHECK_RL_WIDEONE"), rlFirst, false) ? 1 : 2; up > 0; up--) { Level *c = lv_up(lv_lean(l), up); bool ok = rl_try_raise(x, c, mark, false); w_report(x, c, ok, "type"); if (ok) break; }
  }
  srelease(m);
}
/* MLCHECK_RL_WIDEFIELD=<prefix>,...: the statements a structure or a proposition quantifies over all types of
   (a law: forall X : Type, ...) are taken for types up to two stages higher, where that has a solution */
/* MLCHECK_RL_WIDESKIP=<name>:<k>,...: not the k-th of them (from 0) in these declarations: an index of dependent sums,
   each of which is a stage above its index */
static int wideNth = 0;
/* <name>:<k>^1: only one stage */
static int wideUp(void) {
  int k = wideNth++;
  for (const char *q = getenv("MLCHECK_RL_WIDESKIP"); q && *q; ) {
    size_t l = strcspn(q, ":"); if (q[l] != ':') break;
    char *e; long n = strtol(q + l + 1, &e, 10);
    if (strncmp(q, rlFirst, l) == 0 && (rlFirst[l] == 0 || strcmp(rlFirst + l, ".mk") == 0) && n == k) return *e == '^' ? atoi(e + 1) : 0;
    q += l; q += strcspn(q, ","); if (*q == ',') q++;
  }
  return 2;
}
/* MLCHECK_RL_WIDEIDX=<name>:<k>,...: a type that t gives to <name> as its k-th argument (from 0) goes up one stage
   at most: products over it are a stage above it */
static bool isIndexTy(Term *t, Term *v, IMap *seen) {
  uint64_t o; if (!t || !fvs_member(varId(v), t->fvs) || im_find(seen, t->id, &o)) return false;
  im_insert(seen, t->id, 1);
  if (t->kind == K_APP) {
    size_t m = smark(); Spine sp = spine(t); bool hit = false;
    if (sp.h->kind == K_CONST) {
      const char *nm = name_str(sp.h->x);
      for (const char *q = getenv("MLCHECK_RL_WIDEIDX"); q && *q && !hit; ) {
        size_t l = strcspn(q, ":"); if (q[l] != ':') break;
        int k = atoi(q + l + 1); hit = strlen(nm) == l && strncmp(q, nm, l) == 0 && k < sp.n && sp.args[k] == v;
        q += l; q += strcspn(q, ","); if (*q == ',') q++;
      }
    }
    srelease(m); if (hit) return true;
    return isIndexTy(t->u.c.a, v, seen) || isIndexTy(t->u.c.b, v, seen);
  }
  if (t->kind == K_PI || t->kind == K_LAM) return isIndexTy(varTy(t->u.c.a), v, seen) || isIndexTy(t->u.c.b, v, seen);
  return false;
}
static void wideDeep(Term *t, uint8_t *mark, IMap *seen) {
  uint64_t v; if (!t || !t->pad || im_find(seen, t->id, &v)) return;
  im_insert(seen, t->id, 1);
  switch (t->kind) {
    case K_SORT: case K_CONST: case K_VAR: case K_LIT: return;
    case K_PROJ: wideDeep(t->u.pj.e, mark, seen); return;
    case K_APP: wideDeep(t->u.c.a, mark, seen); wideDeep(t->u.c.b, mark, seen); return;
    default: {
      Level *l = typeBinder(t->u.c.a); int x = l && !lv_lean(l)->hp ? rl_binder_unknown(l) : -1;
      /* not under an exists: what it gives would then be higher for whoever takes it out */
      if (x >= 0) { int up = t->kind == K_PI || strstr(rlFirst, "._unary") ? wideUp() : 0; if (up > 1 && getenv("MLCHECK_RL_WIDEIDX")) { IMap s2; im_init(&s2, 64); if (isIndexTy(t->u.c.b, t->u.c.a, &s2)) up = 1; im_free(&s2); } if (up > 0 && !mark[x] && !rl_seeded(x)) for (; up > 0; up--) { Level *c = lv_up(lv_lean(l), up); bool ok = rl_try_raise(x, c, mark, false); w_report(x, c, ok, "field"); if (ok) break; } }
      else wideDeep(varTy(t->u.c.a), mark, seen);
      wideDeep(t->u.c.b, mark, seen); return; }
  }
}
static void rl_wideFields(CDecl *d) {
  const char *e = getenv("MLCHECK_RL_WIDEFIELD"); if (!e || !d->ty || !inList(e, rlFirst, false)) return;
  if (d->kind != C_CTOR && d->kind != C_DEF) return;
  wideNth = 0;
  int nu = rl_nunknowns(); if (nu == 0) return;
  Term *r = d->ty; while (r->kind == K_PI) r = r->u.c.b;
  if (d->kind == C_DEF && !(r->kind == K_SORT && lv_lean(r->u.l)->kind == L_ZERO)) return;
  size_t m = smark();
  uint8_t *mark = salloc(nu); memset(mark, 0, nu); IMap seen; im_init_s(&seen, 64);
  /* the types that carry one of the algebraic structures of WIDEKEEP stay, as in rl_wideType */
  { IMap s2; im_init(&s2, 64); wideKeep(d->ty, getenv("MLCHECK_RL_WIDEKEEP"), mark, &s2); if (d->kind == C_DEF) wideKeep(d->value, getenv("MLCHECK_RL_WIDEKEEP"), mark, &s2); im_free(&s2); }
  if (d->kind == C_DEF) { Term *t = d->value; while (t->kind == K_LAM) t = t->u.c.b; wideDeep(t, mark, &seen); }
  else { int bi = 0; for (Term *t = d->ty; t->kind == K_PI; t = t->u.c.b, bi++) if (bi >= d->np && !typeBinder(t->u.c.a)) { Term *a = t->u.c.a; wideDeep(a->kind == K_VAR ? varTy(a) : a, mark, &seen); } }
  srelease(m);
}
/* MLCHECK_RL_USUAL=<k>: the level of a type bound inside a definition (POLYBOUND), where it is not a free level of the
   declaration that uses the definition, is k where that fits, not the least one: so that those who use it agree */
static bool isStored(int p);
static int *usX = NULL; static int nusX = 0, capusX = 0;
static void usNote(int u) { if (rl_seeded(u)) return; for (int i = 0; i < nusX; i++) if (usX[i] == u) return; if (nusX == capusX) { capusX = capusX ? 2 * capusX : 64; usX = xrealloc(usX, capusX * sizeof(int)); } usX[nusX++] = u; }
static void usTerm(Term *t, IMap *seen) {
  uint64_t v; if (!t || !t->pad || im_find(seen, t->id, &v)) return;
  im_insert(seen, t->id, 1);
  if (t->kind == K_CONST) {
    CDecl *d = lookup(t->x);
    if (d && d->nseeds > 0 && t->u.ls->n == d->nlps) for (int k = d->nlps - d->nseeds; k < d->nlps; k++) if (isStored(d->lps[k])) lv_unknowns(t->u.ls->l[k], usNote);
    return;
  }
  if (t->kind == K_VAR) { usTerm(varTy(t), seen); return; }
  if (t->kind == K_PROJ) { usTerm(t->u.pj.e, seen); return; }
  if (t->kind == K_APP || t->kind == K_LAM || t->kind == K_PI || t->kind == K_LET) { usTerm(t->u.c.a, seen); usTerm(t->u.c.b, seen); }
}
static bool rl_usualTry(int lo, int hi, Level *c, double t1) {   /* all, or by halves */
  if (hi <= lo || rl_late || now_sec() > t1) return false;
  if (rl_try_raise_set(usX + lo, hi - lo, c)) return true;
  if (hi - lo == 1) return false;
  int mi = (lo + hi) / 2; bool a = rl_usualTry(lo, mi, c, t1), b = rl_usualTry(mi, hi, c, t1); return a || b;
}
static void rl_usual(void) {
  const char *e = getenv("MLCHECK_RL_USUAL"); if (!e || rl_nunknowns() == 0) return;
  const char *in = getenv("MLCHECK_RL_USUALIN"); if (in && !inList(in, rlFirst, false)) return;   /* only in the declarations of this list */
  nusX = 0; IMap seen; im_init(&seen, 256);
  for (int i = 0; i < nrlAdded; i++) { usTerm(rlAdded[i]->ty, &seen); if (rlAdded[i]->kind == C_DEF) usTerm(rlAdded[i]->value, &seen); }
  im_free(&seen);
  if (nusX) rl_usualTry(0, nusX, lv_up(lv_zero, atoi(e)), now_sec() + 4);
}
static File *rlFile = NULL;
static void forgetTemp(File *f);
static void rl_drop(void) {
  { extern void clearPadTy(void); clearPadTy(); }
  if (!rl_recycle) return;
  clearTemp(); clearCaches(); if (rlFile) forgetTemp(rlFile);
  dropUnknownNodes();
}
static void rl_checkPatched(const char *what, Term *t) {
  if (t && (t->kind == 0xFF || t->pad)) { printf("    %s: %s still has unknowns after the solution was applied\n", rlFirst, what); fflush(stdout); fatal("relevelling: unknowns left in a declaration"); }
}
/* MLCHECK_RL_SEEDSTAT: how many unknowns the type of a declaration has (what height polymorphism would
   make parameters of), as a histogram at the end */
static long rlSeeded = 0, rlSeedFail = 0;
static long seedHist[8]; static int *seedSeen = NULL; static int nseedSeen = 0, capseedSeen = 0;
static Level **seedGrp = NULL; static Level *seedCur = NULL;
/* MLCHECK_RL_POLYSTORE=1: every field that is a type, of every inductive type of MLCHECK_RL_POLYIND, has a level of its own
   (as MLCHECK_RL_POLYFIELD, without a list). The parameters made for these are named $1000 on, and what stores or is defined by
   a constant with such a parameter carries it: the other fields of an inductive type, and the value of a definition that is a
   type or a proposition, which its own type does not show. A declaration has one for each such parameter of each constant. */
static bool polyStore(void) { static int on = -1; if (on < 0) on = getenv("MLCHECK_RL_POLYSTORE") ? 1 : 0; return on; }
/* MLCHECK_RL_POLYBOUND=1, or a list of prefixes: a type bound inside the value of a definition that is a proposition or a type
   ("exists X : Type, ..", "forall X : Type, .."), and inside the fields of an inductive type of MLCHECK_RL_POLYIND, has a level
   of its own, made and carried like that of a stored type; those bound in one definition, or in one inductive type, share one
   (a smaller type can stand where a larger one is asked for). Works with or without
   MLCHECK_RL_POLYSTORE. A prefix with - before it is left out, and = at its end stands for that name only. The binders of a
   theorem's statement need nothing: MLCHECK_RL_POLYTHM has them already. */
static bool inList(const char *e, const char *nm, bool whole);
static bool polyBound(void) { static const char *e; static int i = 0; if (!i) { i = 1; e = getenv("MLCHECK_RL_POLYBOUND"); if (e && !*e) e = NULL; } return e && (strcmp(e, "1") == 0 || inList(e, rlFirst, false)); }
static bool polyAny(void) { static int on = -1; if (on < 0) on = getenv("MLCHECK_RL_POLYSTORE") || getenv("MLCHECK_RL_POLYBOUND") ? 1 : 0; return on; }
static bool isStored(int p) { const char *n = name_str(p); return n[0] == '$' && atoi(n + 1) >= 1000; }
static bool storeOn = false;         /* off in the second try, when the levels do not fit with them */
static bool storeCur = false;        /* seedNote: what is noted is a stored type's level */
static int storeKey = -1, storeName = -1;   /* and the constant and its parameter that it is carried from, if it is to be shared */
static int *seedKey = NULL; static uint8_t *seedSt = NULL;   /* per entry of seedSeen: the group that shares a parameter (-1: none), stored or not */
static int storeGroup(void) {   /* a number for the pair of constant and parameter */
  static int *g = NULL; static int n = 0, cap = 0;
  if (storeName < 0) return -1;
  for (int i = 0; i < n; i++) if (g[2 * i] == storeName && g[2 * i + 1] == storeKey) return i;
  if (n == cap) { cap = cap ? 2 * cap : 64; g = xrealloc(g, 2 * cap * sizeof(int)); }
  g[2 * n] = storeName; g[2 * n + 1] = storeKey; return n++;
}
static void seedNote(int u) {
  for (int i = 0; i < nseedSeen; i++) if (seedSeen[i] == u) { if (storeCur) { seedSt[i] = 1; if (seedKey[i] < 0) seedKey[i] = storeGroup(); } return; }
  if (nseedSeen == capseedSeen) { capseedSeen = capseedSeen ? 2 * capseedSeen : 64; seedSeen = xrealloc(seedSeen, capseedSeen * sizeof(int)); seedGrp = xrealloc(seedGrp, capseedSeen * sizeof(Level *)); seedKey = xrealloc(seedKey, capseedSeen * sizeof(int)); seedSt = xrealloc(seedSt, capseedSeen); }
  seedKey[nseedSeen] = storeCur ? storeGroup() : -1; seedSt[nseedSeen] = storeCur;
  seedGrp[nseedSeen] = seedCur; seedSeen[nseedSeen++] = u;
}
/* the unknowns of a type that can become seed parameters: those of its sorts (with the Lean level of the
   sort) and those given for the seed parameters of its constants (no Lean level); not the unknowns of other
   level arguments, which follow from these */
bool tc_monoTy(CDecl *d);
static bool seedCanon = false;
static bool seedConsts = false;   /* MLCHECK_RL_POLYFOR: the levels of the structures in the type that grow with the stage, not the sorts */
static bool seedCarried = false;   /* only the levels of stored types that the constants carry, shared (storeGroup) */
/* MLCHECK_RL_POLYCARRY=1, or a list of prefixes: what is stored or is the value of a definition that is a type or a proposition
   carries all the free levels of its constants, not only those of stored types ($1000 on). Without this the others are fixed
   there, at the least level, and with them what every user of the definition says about these constants */
static bool polyCarry(void) { static const char *e; static int i = 0; if (!i) { i = 1; e = getenv("MLCHECK_RL_POLYCARRY"); if (e && !*e) e = NULL; } return e && (strcmp(e, "1") == 0 || inList(e, rlFirst, false)); }
static bool carryOff = false, carried = false;   /* MLCHECK_RL_POLYCARRYMAX: tried, with too many levels; something was carried */
static bool carryAll = false;   /* MLCHECK_RL_POLYCARRYDEF: the value of such a definition is read */
static void seedStored(Term *t, CDecl *d, bool share) {
  seedCur = NULL; storeCur = true;
  for (int k = d->nlps - d->nseeds; k < d->nlps; k++) if (isStored(d->lps[k]) || (share && !carryOff && (carryAll || polyCarry()) && (carried = true))) { storeName = share ? t->x : -1; storeKey = d->lps[k]; lv_unknowns(t->u.ls->l[k], seedNote); }
  storeCur = false; storeName = -1;
}
static void seedTerm(Term *t, IMap *seen) {
  uint64_t v;
  if (!t || !t->pad || im_find(seen, t->id, &v)) return;
  im_insert(seen, t->id, 1);
  if (t->kind == K_SORT && (seedConsts || seedCarried)) return;
  if (t->kind == K_SORT) { seedCur = lv_lean(t->u.l); lv_unknowns(t->u.l, seedNote); return; }
  if (t->kind == K_CONST) {
    CDecl *d = lookup(t->x);
    if (storeOn && d && d->nseeds > 0 && t->u.ls->n == d->nlps) seedStored(t, d, seedCarried);
    if (seedCarried) return;
    /* MLCHECK_RL_POLYCANON: a seed parameter of a constant follows from the types that the constant is applied to,
       so its least value is the one to take, except for the structures with parameters for their fields */
    if (seedCanon && d && d->nseeds > 0 && !inList(getenv("MLCHECK_RL_POLYFIELD"), name_str(t->x), true)) return;
    if (d && d->nseeds > 0 && t->u.ls->n == d->nlps) { seedCur = NULL; for (int k = d->nlps - d->nseeds; k < d->nlps; k++) lv_unknowns(t->u.ls->l[k], seedNote); }
    else if (seedConsts && d && tc_monoTy(d)) for (int k = 0; k < t->u.ls->n; k++) if (d->mono[k] && !(d->cumState == 2 && k < d->cumN && d->cum[k])) { seedCur = NULL; lv_unknowns(t->u.ls->l[k], seedNote); }
    return;
  }
  if (t->kind == K_VAR) { seedTerm(varTy(t), seen); return; }
  if (t->kind == K_PROJ) { seedTerm(t->u.pj.e, seen); return; }
  if (t->kind == K_LIT) return;
  seedTerm(t->u.c.a, seen); seedTerm(t->u.c.b, seen);
}
/* the levels of the types that are bound in t, by a function type or a function (what "exists" is given) */
static void seedBound(Term *t, IMap *seen) {
  uint64_t v;
  if (!t || !t->pad || im_find(seen, t->id, &v)) return;
  im_insert(seen, t->id, 1);
  switch (t->kind) {
    case K_SORT: case K_CONST: case K_LIT: return;
    case K_VAR: seedBound(varTy(t), seen); return;
    case K_PROJ: seedBound(t->u.pj.e, seen); return;
    case K_APP: seedBound(t->u.c.a, seen); seedBound(t->u.c.b, seen); return;
    default: {
      Level *l = typeBinder(t->u.c.a);
      if (l) { seedCur = lv_lean(l); storeCur = true; storeName = name_intern(rlFirst); storeKey = -2; lv_unknowns(l, seedNote); storeCur = false; storeName = -1; }
      seedBound(t->u.c.a, seen); seedBound(t->u.c.b, seen); return; }
  }
}
/* the seeds a term mentions through the solutions of its unknowns, and the declarations of the unit it refers to */
static SeedSet mkMask; static const int *mkSeeds; static int mkNs; static uint64_t mkRefs;
static void mkNote(int u) { rl_seedMask(u, mkSeeds, mkNs, &mkMask); }
static void maskTerm(Term *t, IMap *seen) {
  uint64_t v;
  if (!t || im_find(seen, t->id, &v)) return;
  im_insert(seen, t->id, 1);
  if (t->kind == K_SORT) { lv_unknowns(t->u.l, mkNote); return; }
  if (t->kind == K_CONST) {
    for (int k = 0; k < t->u.ls->n; k++) lv_unknowns(t->u.ls->l[k], mkNote);
    CDecl *d = lookup(t->x);
    if (d) for (int i = 0; i < nrlAdded && i < 64; i++) if (rlAdded[i] == d) mkRefs |= (uint64_t)1 << i;
    return;
  }
  if (t->kind == K_VAR) { maskTerm(varTy(t), seen); if (varValOpt(t)) maskTerm(varValOpt(t), seen); return; }
  if (t->kind == K_PROJ) { maskTerm(t->u.pj.e, seen); return; }
  if (t->kind == K_LIT) return;
  maskTerm(t->u.c.a, seen); maskTerm(t->u.c.b, seen);
}
static void seedStat(CDecl *d) {
  nseedSeen = 0; IMap seen; im_init(&seen, 256); seedTerm(d->ty, &seen); im_free(&seen);
  int n = nseedSeen; int b = n == 0 ? 0 : n <= 2 ? 1 : n <= 5 ? 2 : n <= 10 ? 3 : n <= 20 ? 4 : n <= 50 ? 5 : n <= 200 ? 6 : 7;
  seedHist[b]++;
}
/* a failing part of a unit, per declaration: one line each, a declaration once */
static int *rlPartOwners = NULL; static int nrlPartOwners = 0, caprlPartOwners = 0;
static bool rlQuiet = false;
static void rlPartBad(int owner, const char *msg) {
  if (rlQuiet) return;
  for (int i = 0; i < nrlPartOwners; i++) if (rlPartOwners[i] == owner) return;
  if (nrlPartOwners == caprlPartOwners) { caprlPartOwners = caprlPartOwners ? 2 * caprlPartOwners : 64; rlPartOwners = xrealloc(rlPartOwners, caprlPartOwners * sizeof(int)); }
  rlPartOwners[nrlPartOwners++] = owner;
  rlBadUnits++;
  printf("    %s: HEIGHTS 1 parts fail:%s\n", owner >= 0 ? name_str(owner) : rlFirst, msg); fflush(stdout);
}
/* MLCHECK_RL_SEEDREPAIR=1: free levels that do not fit are merged, or as few as possible given up, not all */
static bool seedRepair(void) { static int on = -1; if (on < 0) on = getenv("MLCHECK_RL_SEEDREPAIR") ? 1 : 0; return on; }
/* does the unit fit with the seeds that it has now? MLCHECK_RL_POLYFORCE=<seed>,.. (for tests): not if one of these is there */
static bool fitParts = false;
static bool rlFits(void) {
  if (rl_late) return false;
  const char *e = getenv("MLCHECK_RL_POLYFORCE");
  if (e) for (int u = 0; u < rl_nunknowns(); u++) { int p = rl_seedName(u); if (p >= 0 && inList(e, name_str(p), true)) return false; }
  Str q; str_init(&q); rlQuiet = true; int b = rl_solve_timed(fitParts ? rlPartBad : NULL, -1, &q); rlQuiet = false; str_free(&q);
  return b == 0;
}
/* MLCHECK_RL_SEEDSFOR=<prefix>:<n>,...: the declarations with these prefixes (<name>=: this one only) have at most n free
   levels, the others as many as MLCHECK_RL_MAXSEEDS says; the first entry that fits counts. An inductive type stands for its
   constructors and recursors too */
static int seedMax(int max) {
  static const char *e; static int init = 0; if (!init) { init = 1; e = getenv("MLCHECK_RL_SEEDSFOR"); }
  for (const char *q = e; q && *q; ) {
    size_t l = strcspn(q, ","), c = l; while (c > 0 && q[c - 1] != ':') c--;
    if (c > 1) {
      size_t k = c - 1; bool whole = q[k - 1] == '='; if (whole) k--;
      if (k > 0 && strncmp(q, rlFirst, k) == 0 && (!whole || rlFirst[k] == 0)) { int n = atoi(q + c); return n < 0 ? 0 : n > MAX_SEEDS ? MAX_SEEDS : n; }
    }
    q += l; if (*q == ',') q++;
  }
  return max;
}
static void rl_close(void) {
  if (!rl_on) return;
  if (nrlAdded == 0 && rl_nconstraints() == 0) { certFlush(true); expFlush(true); nrlAdded = 0; rl_drop(); return; }
  Str rep; str_init(&rep);
  bool parts = mono_on && (rlGroup || nrlAdded != 1);
  nrlPartOwners = 0;
  { const char *dn = getenv("MLCHECK_RL_DUMP"); rl_wantBlame = (dn && strcmp(dn, rlFirst) == 0) || getenv("MLCHECK_RL_BLAME"); }
  /* MLCHECK_RL_POLY: height polymorphism. The unknowns of the unit's types that nothing bounds from above
     become new level parameters of its declarations (each use chooses them); if the constraints do not
     hold for all values of them, the plain least solution is taken as before. */
  static int poly = -1, maxSeeds = 24;
  static int polyThm = 0;
  if (poly < 0) { poly = getenv("MLCHECK_RL_POLY") ? 1 : 0; polyThm = poly && strcmp(getenv("MLCHECK_RL_POLY"), "thm") == 0; const char *e = getenv("MLCHECK_RL_MAXSEEDS"); if (e) maxSeeds = atoi(e); if (maxSeeds > MAX_SEEDS) { printf("    MLCHECK_RL_MAXSEEDS: %d is over the limit, %d is taken\n", maxSeeds, MAX_SEEDS); maxSeeds = MAX_SEEDS; } }
  int seeds[MAX_SEEDS]; int ns = 0; int lim = seedMax(maxSeeds);
  /* MLCHECK_RL_POLYFOR=<prefix>,...: these declarations keep their free heights as level parameters of their own */
  static const char *pf; static int pfi = 0; if (!pfi) { pfi = 1; pf = getenv("MLCHECK_RL_POLYFOR"); }
  bool named = false;
  if (pf) for (const char *q = pf; *q && !named; ) { size_t l = strcspn(q, ","); const char *nm = rlFirst; if (l && strncmp(nm, q, l) == 0 && (nm[l] == 0 || nm[l] == '.')) named = true; q += l; if (*q == ',') q++; }
  /* MLCHECK_RL_POLYTHM=<prefix>,...: the theorems of these prefixes alone, all their free heights (as MLCHECK_RL_POLY=thm) */
  bool thmFor = false;
  if (!named && !poly && nrlAdded == 1 && rlAdded[0]->kind == C_THM) thmFor = inList(getenv("MLCHECK_RL_POLYTHM"), rlFirst, false);
  /* MLCHECK_RL_POLYDEF=<prefix>,...: the same for the plain definitions of these prefixes */
  bool defFor = !named && !poly && !rlGroup && nrlAdded == 1 && rlAdded[0]->kind == C_DEF && inList(getenv("MLCHECK_RL_POLYDEF"), rlFirst, false);
  if (defFor) thmFor = true;
  /* MLCHECK_RL_POLYIND=<prefix>,...: and for these inductive types, with their constructors and recursors */
  bool indFor = !named && !poly && nrlAdded > 1 && inList(getenv("MLCHECK_RL_POLYIND"), rlFirst, false);
  if (indFor) for (int i = 0; i < nrlAdded; i++) if (rlAdded[i]->kind != C_IND && rlAdded[i]->kind != C_CTOR && rlAdded[i]->kind != C_REC) indFor = false;
  if (indFor) thmFor = true;
  int bad = 0; bool certBad = false, stmtFreed = false;
  bool storeTry = polyAny() && thmFor; carryOff = false;
 seedAgain:
  if ((poly || named || thmFor) && nrlAdded > 0 && !g_given) {
    bool ok = true;
    for (int i = 0; i < nrlAdded; i++) if (rlAdded[i]->kind == C_QUOT || rlAdded[i]->nlps > (maxSeeds > 48 ? 16 : 64 - maxSeeds)) { ok = false; if (rlAdded[i]->kind != C_QUOT) printf("    [no free levels] %s: it has %d levels of its own already\n", rlFirst, rlAdded[i]->nlps); break; }
    /* MLCHECK_RL_POLY=thm: theorems only. Their constants occur in proofs, not in types, so the seeds of one
       declaration never become unknowns in the type of another. */
    if (!named && polyThm && !(nrlAdded == 1 && rlAdded[0]->kind == C_THM)) ok = false;
    if (ok) {
      nseedSeen = 0; carried = false; seedConsts = named;
      { static int canon = -1; if (canon < 0) { const char *e = getenv("MLCHECK_RL_POLYCANON"); canon = !e ? 0 : strcmp(e, "def") == 0 ? 1 : strncmp(e, "def:", 4) == 0 ? 3 : 2; }
        seedCanon = canon == 2 || (canon == 1 && (defFor || indFor)) || (canon == 3 && (defFor || indFor) && inList(getenv("MLCHECK_RL_POLYCANON") + 4, rlFirst, false)); }   /* def[:<prefix>,..]: of definitions and types only; a theorem's parameters are chosen at each use */
      storeOn = storeTry;
      for (int i = 0; i < nrlAdded; i++) {
        /* not the sort a type former ends in: that one follows from the rest */
        IMap seen; im_init(&seen, 256);
        Term *t = rlAdded[i]->ty;
        int bi = 0;
        while (t->kind == K_PI && !(indFor && bi++ >= rlAdded[i]->np)) { seedTerm(t->u.c.a, &seen); t = t->u.c.b; }   /* of an inductive type its parameters only */
        /* MLCHECK_RL_POLYFIELD=<name>,...: and the fields of these structures that are types (I : Type) */
        if (indFor && rlAdded[i]->kind == C_CTOR && (storeOn || inList(getenv("MLCHECK_RL_POLYFIELD"), rlFirst, true)))
          for (; t->kind == K_PI; t = t->u.c.b) {
            if (typeBinder(t->u.c.a)) { if (storeOn && !polyStore() && !inList(getenv("MLCHECK_RL_POLYFIELD"), rlFirst, true)) continue; storeCur = storeOn; seedTerm(varTy(t->u.c.a), &seen); storeCur = false; }
            else if (storeOn) { seedCarried = true; seedTerm(varTy(t->u.c.a), &seen); seedCarried = false; if (polyBound()) { IMap s2; im_init(&s2, 256); seedBound(varTy(t->u.c.a), &s2); im_free(&s2); } }
          }
        /* MLCHECK_RL_POLYCARRYDEF=<prefix>,...: these definitions, whose value is no type, carry the levels that only their value has */
        if (storeOn && defFor && t->kind != K_SORT && !carryOff && getenv("MLCHECK_RL_POLYCARRYDEF") && inList(getenv("MLCHECK_RL_POLYCARRYDEF"), rlFirst, false)) {
          IMap s2; im_init(&s2, 256); carryAll = seedCarried = true; seedTerm(rlAdded[i]->value, &s2); carryAll = seedCarried = false; im_free(&s2); }
        if (storeOn && defFor && t->kind == K_SORT) { IMap s2; im_init(&s2, 256); seedCarried = true; seedTerm(rlAdded[i]->value, &s2); seedCarried = false; im_free(&s2); if (polyBound()) { im_init(&s2, 256); Term *b = rlAdded[i]->value; while (b->kind == K_LAM) b = b->u.c.b; seedBound(b, &s2); im_free(&s2); } }
        if (t->kind != K_SORT && !indFor) seedTerm(t, &seen);
        im_free(&seen);
      }
      ns = rl_seed(seedSeen, seedGrp, nseedSeen, seeds, lim, storeOn && !getenv("MLCHECK_RL_BOUNDEACH") ? seedKey : NULL, storeOn ? seedSt : NULL);
      /* MLCHECK_RL_POLYCARRYMAX=n: what would have more than n free levels with those it carries does not carry them */
      { static int cm = -1; if (cm < 0) { const char *e = getenv("MLCHECK_RL_POLYCARRYMAX"); cm = e ? atoi(e) : 0; }
        if (carried && cm > 0 && ns + rl_seedCut > cm) { if (ns > 0) rl_unseed(); ns = 0; carryOff = true; goto seedAgain; } }
      if (rl_seedCut) { printf("    [free levels cut off] %s: %d are free, %d over the limit are not\n", rlFirst, ns, rl_seedCut); fflush(stdout); }
    }
  }
  if (ns > 0) {
    Str rq; str_init(&rq);
    rlQuiet = true; bad = rl_solve_timed(parts ? rlPartBad : NULL, -1, &rq); rlQuiet = false;
    str_free(&rq);
    if (getenv("MLCHECK_RL_POLYFORCE")) { fitParts = parts; bad = !rlFits(); }
    bool stored = false; for (int k = 0; k < ns; k++) if (isStored(seeds[k])) stored = true;
    if (bad && seedRepair()) {   /* merge or drop as few as possible, then again */
      int n0 = ns, n = ns, round = 0; double t0 = now_sec();
      int all[MAX_SEEDS]; memcpy(all, seeds, sizeof all); rl_seedSave(); fitParts = parts;
      while (bad && !rl_late && round < 40 && now_sec() - t0 < 8 && (n = rl_seedRepair(seeds, n)) > 0) {
        round++; str_init(&rq); rlQuiet = true; bad = rl_solve_timed(parts ? rlPartBad : NULL, -1, &rq); rlQuiet = false; str_free(&rq);
      }
      bool slow = false;
      if (bad && !rl_late) { memcpy(seeds, all, sizeof all); slow = true; n = rl_seedKeep(seeds, n0, rlFits); bad = n > 0 && !rl_late ? 0 : 1; }
      if (bad) { rl_unseed(); ns = n0; memcpy(seeds, all, sizeof all); }
      if (!bad) { stored = false; for (int k = 0; k < n; k++) if (isStored(seeds[k])) stored = true; }
      printf("    [levels repaired] %s: %d seeds, %d left, %d rounds%s%s\n", rlFirst, n0, bad ? 0 : n, round, slow ? ", slow way" : "", bad ? ", no fit" : "");
      if (!bad) ns = n;
    }
    if (bad && stored) { printf("    [stored levels do not fit] %s (%d seeds)\n", rlFirst, ns); rl_unseed(); ns = 0; storeTry = false; goto seedAgain; }   /* again without them */
    if (bad) { if (getenv("MLCHECK_RL_POLYDEBUG")) { printf("    [seeds fail] %s (%d seeds)\n", rlFirst, ns); fflush(stdout); } rl_unseed(); ns = 0; rlSeedFail++; }
  }
  { static double ls = -1; if (ls < 0) { const char *e = getenv("MLCHECK_RL_LASTSECS"); ls = e ? atof(e) : 0; } if (ns == 0 && ls > 0) rl_moreTime(ls); }
  if (ns == 0) bad = rl_solve_timed(parts ? rlPartBad : NULL, -1, &rep);
  if (g_given) { if (bad) printf("    %s: given, HEIGHTS %d constraints fail:%s\n", rlFirst, bad, rep.s ? rep.s : ""); nrlAdded = 0; rlGroup = false; rlStmtMark = -1; str_free(&rep); rl_drop(); rl_begin(); return; }
  rl_wantBlame = false;
  rlUnits++;
  { const char *dn = getenv("MLCHECK_RL_DUMP"); if (dn && strcmp(dn, rlFirst) == 0) { printf("    constraints of %s:\n", rlFirst); rl_dump(); } }
  { const char *cn = getenv("MLCHECK_RL_UNSATCORE");
    if (cn && bad && (strcmp(cn, "1") == 0 || strcmp(cn, "all") == 0 || strcmp(cn, rlFirst) == 0)) {
      printf("    %s does not fit; the clash:\n", rlFirst); fflush(stdout); rl_core(rlFirst); } }
  if (bad && !rl_late && rlStmtMark >= 0 && !rlGroup && nrlAdded == 1) {
    /* the statement alone: if it has a solution, the proof is what fails (to be proved again) */
    Str rep2; str_init(&rep2);
    int bad2 = rl_solve_timed(NULL, rlStmtMark, &rep2);
    if (!bad2) { rlProofBad++; printf("    %s: PROOF-HEIGHTS %d constraints fail (the statement is solved alone):%s\n", rlFirst, bad, rep.s ? rep.s : ""); fflush(stdout); bad = 0; certBad = true;
      /* MLCHECK_RL_STMTFREE=1: the statement gets free levels of its own, so that what uses it is not held to the ones it
         would have without any. The proof is still counted as failing, and is to be proved at these levels */
      if (thmFor && !stmtFreed && getenv("MLCHECK_RL_STMTFREE")) { stmtFreed = true; str_free(&rep2); str_free(&rep); str_init(&rep); storeTry = polyAny(); goto seedAgain; } }
    else { rlBadUnits++; printf("    %s: HEIGHTS (statement) %d constraints fail:%s\n", rlFirst, bad2, rep2.s ? rep2.s : ""); fflush(stdout); }
    str_free(&rep2);
  }
  else if (bad && parts) { }
  else if (bad) { rlBadUnits++; printf("    %s: HEIGHTS %d constraints fail:%s\n", rlFirst, bad, rep.s ? rep.s : ""); fflush(stdout); }
  else if (cfg.verbose) printf("    %s: heights ok (%d unknowns, %ld constraints)\n", rlFirst, rl_nunknowns(), rl_nconstraints());
  str_free(&rep);
  { static int ss = -1; if (ss < 0) ss = getenv("MLCHECK_RL_SEEDSTAT") ? 1 : 0; if (ss) for (int i = 0; i < nrlAdded; i++) seedStat(rlAdded[i]); }
  if (!bad && thmFor && !indFor && ns > 0) rl_wideType(rlAdded[0]);   /* what is bounded, hence no seed */
  if (!bad && ns > 0) {
    /* the seeds: level parameters, after its own, of each declaration of the unit that mentions them; an
       inductive type and its constructors agree, a recursor has theirs and its own */
    rlSeeded++;
    SeedSet *mask = salloc((nrlAdded + 1) * sizeof(SeedSet)); uint64_t *refs = salloc((nrlAdded + 1) * sizeof(uint64_t));
    for (int i = 0; i < nrlAdded; i++) {
      CDecl *d = rlAdded[i];
      memset(&mkMask, 0, sizeof mkMask); mkRefs = 0; mkSeeds = seeds; mkNs = ns;
      IMap seen; im_init(&seen, 256);
      maskTerm(d->ty, &seen);
      if (d->kind == C_DEF) maskTerm(d->value, &seen);
      if (d->kind == C_REC) for (int k = 0; k < d->nrules; k++) maskTerm(d->rules[k].rhs, &seen);
      im_free(&seen);
      mask[i] = mkMask; refs[i] = nrlAdded <= 64 ? mkRefs : ~(uint64_t)0;
    }
    if (nrlAdded > 64) { SeedSet all = {{0}}; for (int i = 0; i < nrlAdded; i++) ss_join(&all, &mask[i]); for (int i = 0; i < nrlAdded; i++) mask[i] = all; }
    else for (bool ch = true; ch; ) {
      ch = false;
      for (int i = 0; i < nrlAdded; i++) for (int j = 0; j < nrlAdded; j++) if (i != j && ((refs[i] >> j) & 1)) {
        if (ss_join(&mask[i], &mask[j])) ch = true;
        if (rlAdded[i]->kind != C_REC && ss_join(&mask[j], &mask[i])) ch = true;
      }
    }
    for (int i = 0; i < nrlAdded; i++) {
      CDecl *d = rlAdded[i];
      int nm = 0; for (int k = 0; k < ns; k++) if (ss_has(&mask[i], k)) nm++;
      if (nm == 0) continue;
      int *nl = palloc((d->nlps + nm) * sizeof(int));
      for (int k = 0; k < d->nlps; k++) nl[k] = d->lps[k];
      int q = d->nlps; for (int k = 0; k < ns; k++) if (ss_has(&mask[i], k)) nl[q++] = seeds[k];
      if (d->sortLike) { uint8_t *x = palloc(d->nlps + nm); memset(x, 0, d->nlps + nm); memcpy(x, d->sortLike, d->nlps); d->sortLike = x; }
      d->plain = NULL;
      d->lps = nl; d->nlps += nm; d->nseeds = nm;
    }
    g_padConsts = nrlAdded > 1;
  }
  if (named || indFor) printf("    %s: %d level parameters added\n", rlFirst, bad ? 0 : ns);
  if (!bad && ns == 0 && !getenv("MLCHECK_RL_NOWIDEN")) for (int i = 0; i < nrlAdded; i++) if (!rlGroup || rlAdded[i]->kind == C_CTOR) rl_widen(rlAdded[i], rlAdded[i]->ty);
  if (!bad && ns == 0 && !rlGroup) for (int i = 0; i < nrlAdded; i++) rl_wideType(rlAdded[i]);
  if (!bad) for (int i = 0; i < nrlAdded; i++) rl_wideFields(rlAdded[i]);
  if (!bad) rl_usual();
  bool show = false; { const char *dn = getenv("MLCHECK_RL_SHOW"); show = false; if (dn) { size_t fl = strlen(rlFirst); for (const char *q = dn; *q; ) { size_t l = strcspn(q, ","); if (l == fl && strncmp(q, rlFirst, l) == 0) show = true; q += l; if (*q == ',') q++; } } }
  for (int i = 0; i < nrlAdded; i++) {
    CDecl *d = rlAdded[i];
    d->ty = rl_patch(d->ty);
    if (show) { Str b; str_init(&b); term_toString(&b, 14, d->ty); printf("      [%d] kind %d : %s\n", i, d->kind, b.s); str_free(&b); }
    if (d->kind == C_DEF) d->value = rl_patch(d->value);
    if (show && d->value && getenv("MLCHECK_RL_SHOWVAL")) { Str b; str_init(&b); term_toString(&b, 40, d->value); printf("      [%d] value : %s\n", i, b.s); str_free(&b); }
    if (d->kind == C_REC) for (int k = 0; k < d->nrules; k++) d->rules[k].rhs = rl_patch(d->rules[k].rhs);
    if (d->kind == C_IND && d->level) { LSubst dummy; (void)dummy; d->level = lv_inst(rl_sentinel, 1, d->level); }
  }
  if (rl_recycle) for (int i = 0; i < nrlAdded; i++) {
    CDecl *d = rlAdded[i];
    rl_checkPatched("type", d->ty);
    if (d->kind == C_DEF) rl_checkPatched("value", d->value);
    if (d->kind == C_REC) for (int k = 0; k < d->nrules; k++) rl_checkPatched("rule", d->rules[k].rhs);
  }
  certFlush(!bad && !certBad);   /* a proof whose heights fail has no certificate, though its statement stands */
  expFlush(!bad);
  g_padConsts = false;
  /* what was found out about them before they had their heights and height parameters is found again when it is asked for: it must
     depend on the declaration only, not on when it is asked, and be the same in a round that has the declaration from a level file */
  for (int i = 0; i < nrlAdded; i++) rlAdded[i]->cumState = rlAdded[i]->monoState = 0;
  nrlAdded = 0; rlGroup = false; rlStmtMark = -1;
  rl_drop(); tc_unitEnd();
  { extern void cert_unitEnd(bool); cert_unitEnd(bad || certBad); }
  rl_begin();
}
static void rl_open(File *f, const char *kind, const char *name) {
  if (!rl_on) return;
  bool isInd = strcmp(kind, "ind") == 0, member = strcmp(kind, "ctor") == 0 || strcmp(kind, "rec") == 0;
  /* an inductive type stays open for its constructors and recursors (which may be skipped: only needed
     ones are run); declarations that waited for one of its constants are run after it is closed (drain) */
  if (rlGroup && (member || (isInd && rlPrevInd))) {
    rlPrevInd = isInd; if (strcmp(kind, "rec") == 0) rlSeenRec = true; return;
  }
  rlFile = f;
  rl_close();
  rl_begin(); rl_gen++; im_clear(&f->openC);
  snprintf(rlFirst, sizeof rlFirst, "%s", name);
  rlGroup = isInd; rlPrevInd = isInd; rlSeenRec = false;
}
/* MLCHECK_RL_IMPL=1: a constant c with an implementation Impl.c (lean/Impl.lean) declared before it is,
   for the checker that takes the export, the implementation at c's type. The heights of c's type are
   those of the implementation's: the two types are walked together (the same up to the names Impl.x
   and the bound variables), sorts and level arguments made equal. */
static IMap tieSeen; static bool tieInit = false;
static void tieWalk(Term *a, Term *b) {
  if (a == b || a->kind != b->kind) return;
  uint64_t key = ((uint64_t)a->id << 32) | b->id;
  if (im_find(&tieSeen, key, NULL)) return;
  im_insert(&tieSeen, key, 1);
  switch (a->kind) {
    case K_SORT: if (lv_hgt(a->u.l) != lv_hgt(b->u.l)) rl_log(0, lv_hgt(a->u.l), lv_hgt(b->u.l)); return;
    case K_CONST: {
      if (a->u.ls->n != b->u.ls->n) return;
      if (a->x != b->x) {
        const char *na = name_str(a->x), *nb = name_str(b->x);
        if (strncmp(nb, "Impl.", 5) != 0 || strcmp(nb + 5, na) != 0) return;
      }
      for (int k = 0; k < a->u.ls->n; k++) if (lv_hgt(a->u.ls->l[k]) != lv_hgt(b->u.ls->l[k])) rl_log(0, lv_hgt(a->u.ls->l[k]), lv_hgt(b->u.ls->l[k]));
      return;
    }
    case K_APP: tieWalk(a->u.c.a, b->u.c.a); tieWalk(a->u.c.b, b->u.c.b); return;
    case K_LAM: case K_PI: case K_LET:
      tieWalk(varTy(a->u.c.a), varTy(b->u.c.a));
      if (a->kind == K_LET) tieWalk(varVal(a->u.c.a), varVal(b->u.c.a));
      tieWalk(a->u.c.b, b->u.c.b); return;
    case K_PROJ: tieWalk(a->u.pj.e, b->u.pj.e); return;
    default: return;
  }
}
static void rl_tieImpl(const char *name, int *lps, int nlps, Term *ty) {
  static int on = -1; if (on < 0) on = getenv("MLCHECK_RL_IMPL") != NULL;
  if (!on || !rl_on || strncmp(name, "Impl.", 5) == 0) return;
  char in[4096]; snprintf(in, sizeof in, "Impl.%s", name);
  CDecl *d = lookup(name_intern(in));
  if (!d || d->nlps - d->nseeds != nlps) return;
  LSubst *s = salloc((d->nlps ? d->nlps : 1) * sizeof(LSubst));
  for (int k = 0; k < d->nlps; k++) { s[k].p = d->lps[k]; s[k].l = k < nlps ? lv_param(lps[k]) : lv_zero; }
  Term *it = d->nlps ? instLevels(s, d->nlps, d->ty) : d->ty;
  if (!tieInit) { im_init(&tieSeen, 1024); tieInit = true; }
  im_clear(&tieSeen);
  tieWalk(ty, it);
}
static void add(const char *name, int *lps, int nlps, Term *ty, CDecl *d) {
  rl_note(d); expNote(name, d); rl_tieImpl(name, lps, nlps, ty);
  if (rl_on && !g_given) liftDecl(name, ty);
  promote(ty);
  if (d->kind == C_DEF) promote(d->value);
  if (d->kind == C_REC) for (int k = 0; k < d->nrules; k++) promote(d->rules[k].rhs);
  d->lps = lps; d->nlps = nlps; d->ty = ty;
  if (g_given) { int k = 0; while (k < nlps && name_str(lps[nlps - 1 - k])[0] == '$') k++; d->nseeds = k; }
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
  /* MLCHECK_RL_IMPL: the heights of an implemented type are its implementation's (rl_tieImpl) */
  bool implemented = false;
  if (rl_on && getenv("MLCHECK_RL_IMPL")) { char in[4096]; snprintf(in, sizeof in, "Impl.%s", name_str(I)); implemented = lookup(name_intern(in)) != NULL; }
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
        if (!isPropI && !lv_leq_log(u, level)) err("field in a too large universe");
        /* The strict switch implies MLCHECK_RL_NOINDRULE: in the proved plain-HOL model a structure sits at
           the max of its fields' sorts (the predicative check above), with neither the sum conditions nor the
           recursive +1 below. The field's own sort already carries the strict function rule (lv_pi2), so a
           recursive field (b:B)->T has sort max(sortB+1, level) and the predicative check forces sortB+1<=level;
           carrier:Type u contributes sortOf(Type u)=u+2. Leave the stage model for the normal rule. */
        if (rl_on && rl_stages() && !rl_strict() && !isPropI && !implemented && !getenv("MLCHECK_RL_NOINDRULE")) {
          /* stage model: a field that the type of a later field depends on (a Sigma over it), and the
             domains of a recursive argument (the branching of the trees), are strictly below the type */
          /* the family over v is made of the later fields that depend on it, directly or through one
             another; if all of them are strictly below v's own type in Lean (alpha : Type u, then fields
             over alpha), the family is bounded in v's stage and the sum stays: their heights are kept
             strictly below instead (MLCHECK_RL_INDSTRICT=1, or the names of types: the first form for these) */
          {
            const char *sl = getenv("MLCHECK_RL_INDSTRICT"); bool strict = sl && (!strcmp(sl, "1") || inList(sl, name_str(I), true));
            Term *taint[64]; int nt = 0; taint[nt++] = v;
            Level *dep[64]; int ndep = 0; bool below = !strict, any = false;
            for (Term *tt = b; tt->kind == K_PI; tt = tt->u.c.b) {
              Term *dv = tt->u.c.a; bool hit = false;
              for (int q = 0; q < nt && !hit; q++) hit = fvs_member(varId(taint[q]), varTy(dv)->fvs);
              if (!hit) continue;
              if (nt < 64) taint[nt++] = dv; else below = false;
              Level *w = sortOf(tyOf(varTy(dv)));
              if (lv_isZeroL(w)) continue;
              /* a recursive argument over v is the branching of the trees, not part of the labels */
              if (mentions(varTy(dv))) continue;
              any = true;
              if (ndep < 64) dep[ndep++] = w; else below = false;
              if (below && !lv_leq(lv_mk(L_SUCC, lv_lean(w), NULL, 0), lv_lean(u))) below = false;
            }
            if (any && !overNat(v)) {
              if (below) for (int q = 0; q < ndep; q++) rl_log(1, lv_mk(L_SUCC, lv_hgt(dep[q]), NULL, 0), lv_hgt(u));
              else { rl_log(1, lv_mk(L_SUCC, lv_hgt(u), NULL, 0), lv_hgt(level)); d->bump = true; }
            }
          }
          Term *ft = whnf(varTy(v));
          if (ft->kind == K_PI && mentions(ft))
            for (; ft->kind == K_PI; ft = whnf(ft->u.c.b))
              rl_log(1, lv_mk(L_SUCC, lv_hgt(sortOf(tyOf(varTy(ft->u.c.a)))), NULL, 0), lv_hgt(level));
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
    if ((!lok && !g_given) || ls->n != d->nlps) err("constructor result: universe levels");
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

/* relevelling with a certificate or an export to write: the terms of a unit are kept until it is closed */
static bool rlHold(void) { return rl_on && (cert_on || expDir); }
static void dropProofTier(File *f) { if (rlHold()) return; clearTemp(); clearCaches(); forgetTemp(f); }

static IList *recBlock(const char *name) {
  if (mono_on && monoBlockBase >= 0) return groupList(monoBlockBase);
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
  if (cert_on && !cert_isDone(name)) { int r = tyFact(t); if (rl_on) certDefer(name, kind, lps, nlps, t, NULL, &r, 1); else cert_decl(name, kind, lps, nlps, t, NULL, &r, 1); }
}
static void certValue(const char *name, const char *kind, int *lps, int nlps, Term *t, Term *value) {
  expValue(name, value);
  if (cert_on && !cert_isDone(name)) {
    int r[3]; r[0] = tyFact(value);
    /* relevelling: the value's type may be a subset of the declared one only */
    if (rl_on) { int s = subFact(tyOf(value), t); if (cert_isSub(s)) { r[1] = s; r[2] = tyFact(t); certDefer(name, kind, lps, nlps, t, value, r, 3); return; } } r[1] = cert_get(tyOf(value), t); r[2] = tyFact(t);
    if (rl_on) certDefer(name, kind, lps, nlps, t, value, r, 3); else cert_decl(name, kind, lps, nlps, t, value, r, 3);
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

/* a constant that is not there yet of a proof, -1 if none. The theorem then waits for it before its statement is added:
   other theorems would use the statement with the heights that it has alone, and it gets those that its proof needs */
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

/* the body of a declaration: its outcome (exceptions pass through) */
static OutKind body(DeclCtx *c) {
  File *f = c->f; Sx **l = c->l;
  expCurKind = c->kind;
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
    if (rl_on) liftValue(c->name, value);
    if (subtypeT(tyOf(value), t)) {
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
      } else if (cfg.skipProofs || proofSkipped(c->name)) { add(c->name, c->lps, c->nlps, t, newDecl(C_THM)); res = O_NOPROOF; }
      else {
        { int u = firstUnknown(f, vi); if (u >= 0) raise_unknown(u); }
        add(c->name, c->lps, c->nlps, t, newDecl(C_THM));
        if (rl_on) rlStmtMark = rl_mark();
        Expr *e = exprAt(f, vi);
        if (e->r == RS) {
          if (lv_isZero(levelAt(f, e->a))) res = O_NOPROOF;
          else { free(g_exmsg); g_exmsg = xstrdup("proof does not prove the statement"); res = O_FAILED; }
        } else {
          cfg.inProof = true;
          Handler h2; bool okp = false;
          if (TRY(h2)) {
            Term *value = conv(f, vi, NULL);
            { const char *dn = getenv("MLCHECK_RL_SHOWVAL"); if (dn && strcmp(dn, c->name) == 0) { Str b; str_init(&b); term_toString(&b, 60, value); printf("      proof of %s : %s\n", c->name, b.s); str_free(&b); } }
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
    const char *qn = name_str(mono_base(name_intern(c->name)));
    int k = strcmp(qn, "Quot") == 0 ? 0 : strcmp(qn, "Quot.mk") == 0 ? 1 : strcmp(qn, "Quot.lift") == 0 ? 2 : 3;
    Term *t = convType(f, (int)l[3]->i);
    CDecl *d = newDecl(C_QUOT); d->quot = k;
    add(c->name, c->lps, c->nlps, t, d);
    certStatement(c->name, "quot", c->lps, c->nlps, t);
    return O_TRUSTED;
  }
  if (strcmp(c->kind, "ind") == 0) {
    int np = (int)l[4]->i, ni = (int)l[5]->i;
    Term *t = convType(f, (int)l[3]->i);
    Level *level = resultLevel(t, np + ni);   /* its unknown is the one in t (rl_source): a second one around it would leave the declared type low */
    CDecl *d = newDecl(C_IND); d->np = np; d->ni = ni; d->level = level; d->isRec = l[7]->i == 1;
    d->nctors = l[6]->n; d->ctors = palloc((d->nctors ? d->nctors : 1) * sizeof(int));
    for (int k = 0; k < d->nctors; k++) d->ctors[k] = mono_on ? mangle(name_intern(sx_str(l[6]->l[k])), monoVals, monoN) : name_intern(sx_str(l[6]->l[k]));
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
    CDecl *d = newDecl(C_CTOR); d->ind = mono_on ? mangle(name_intern(sx_str(l[4])), monoVals, monoN) : name_intern(sx_str(l[4])); d->np = (int)l[5]->i; d->nf = (int)l[6]->i;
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
    addDecl(name_intern(c->name), d0); rl_note(d0);
    Sx *rs = l[9]; int nr = rs->n;
    Rule *rules = palloc((nr ? nr : 1) * sizeof(Rule));
    for (int q = 0; q < nr; q++) {
      Sx *r = rs->l[q];
      if (r->k != SX_L || r->n != 3 || r->l[1]->k != SX_I || r->l[2]->k != SX_I) raise_fail("rule");
      rules[q].ctor = mono_on ? mangleAs(name_intern(sx_str(r->l[0])), monoIndVals, monoIndN, false) : name_intern(sx_str(r->l[0])); rules[q].nf = (int)r->l[1]->i;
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
    if (!mono_on) checkLps(c->f, c->lps, c->nlps, idxs, nidx);
    if (implNd) { int id = name_intern(c->name); NdDecl *x = nd_decl(implNd, "", id); plainProj = x && nd_projFnOf(implNd, id); }
    rl_open(c->f, c->kind, c->name);
    rl_owner = name_intern(c->name);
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
/* MLCHECK_DEPS=<file>: per declaration, the constants its expressions refer to (one line: kind,
   name, the names), for the cone of a theorem by declaration */
static FILE *depsF = NULL; static bool depsInit = false;
static int *depSeen = NULL; static int capDepSeen = 0, depStamp = 0;
static int *depName = NULL; static int capDepName = 0;
static void writeDeps(File *f, DeclCtx *c, const int64_t *idxs, int nidx) {
  if (!depsInit) { const char *p = getenv("MLCHECK_DEPS"); if (p) depsF = fopen(p, "wb"); depsInit = true; }
  if (!depsF) return;
  if (f->capex > capDepSeen) { depSeen = xrealloc(depSeen, f->capex * sizeof(int)); memset(depSeen + capDepSeen, 0, (f->capex - capDepSeen) * sizeof(int)); capDepSeen = f->capex; }
  depStamp++;
  fprintf(depsF, "%s\t%s\t", c->kind, c->name);
  int cap = 1024, n = 0; int *st = xmalloc(cap * sizeof(int));
  for (int k = 0; k < nidx; k++) if (idxs[k] >= 0 && idxs[k] < f->nex) st[n++] = (int)idxs[k];
  /* the proof of a theorem also where proofs are skipped */
  if (strcmp(c->kind, "thm") == 0 && c->n == 5 && c->l[4]->k == SX_I && c->l[4]->i >= 0 && c->l[4]->i < f->nex) st[n++] = (int)c->l[4]->i;
  while (n > 0) {
    int i = st[--n];
    if (i < 0 || i >= f->nex || !f->ex[i].set || depSeen[i] == depStamp) continue;
    depSeen[i] = depStamp;
    Expr *e = &f->ex[i];
    if (n + 4 > cap) { cap *= 2; st = xrealloc(st, cap * sizeof(int)); }
    int nm = -1;
    switch (e->r) {
      case RC: nm = e->a; break;
      case RJ: nm = e->a; st[n++] = e->c; break;
      case RA: case RL: case RP: st[n++] = e->a; st[n++] = e->b; break;
      case RLET: st[n++] = e->a; st[n++] = e->b; st[n++] = e->c; break;
      default: break;
    }
    if (nm >= 0) {
      if (nm >= capDepName) { int nc = capDepName ? capDepName : 65536; while (nc <= nm) nc *= 2; depName = xrealloc(depName, nc * sizeof(int)); memset(depName + capDepName, 0, (nc - capDepName) * sizeof(int)); capDepName = nc; }
      if (depName[nm] != depStamp) { depName[nm] = depStamp; fprintf(depsF, "%s\t", name_str(nm)); }
    }
  }
  free(st);
  fputc('\n', depsF);
}
/* MLCHECK_LELIM=<file>: eliminations into a universe above the data.  For a recursor of a recursive
   inductive type I : Sort w used at elimination level v, the condition is v <= w (for I : Prop, w is the
   maximum of I's level arguments).  It is what a model whose sorts are closed under Pi but not under
   unbounded families needs looked at: only such a recursion can make a family of types, indexed by small
   data, whose sizes are unbounded.  A condition with the declaration's own level parameters that is neither
   valid nor refuted is kept for the declaration and instantiated at each use.
   Lines: V (refuted: v > w for all parameters), C (kept), each with declaration, constant, v, w. */
typedef struct { int n, cap; Level **a, **b; } ElimCons;
static FILE *elimF = NULL; static bool elimInit = false; static IMap elimMap; static long elimV = 0, elimC = 0;
static bool elimExempt(const char *nm) {
  static const char *suf[] = { ".below", ".brecOn", ".brecOn.go", ".brecOn.eq", ".binductionOn", ".ibelow", NULL };
  size_t n = strlen(nm);
  for (int i = 0; suf[i]; i++) {
    size_t k = strlen(suf[i]);
    if (n >= k && strcmp(nm + n - k, suf[i]) == 0) return true;
    /* numbered variants of mutual and nested types: .below_1 */
    const char *q = strstr(nm, suf[i]);
    if (q && q[k] == '_') return true;
  }
  return false;
}
static void elimEmit(DeclCtx *c, ElimCons **mine, int via, Level *a, Level *b) {
  if (lv_leq(a, b)) return;
  Str sa, sb; str_init(&sa); str_init(&sb); lv_toString(&sa, a); lv_toString(&sb, b);
  if (lv_leq(lv_succ(b), a)) { elimV++; fprintf(elimF, "V\t%s\t%s\t%s\t%s\n", c->name, name_str(via), sa.s, sb.s); }
  else {
    if (!*mine) { *mine = xmalloc(sizeof(ElimCons)); memset(*mine, 0, sizeof(ElimCons)); }
    ElimCons *m = *mine; bool dup = false;
    for (int i = 0; i < m->n; i++) if (m->a[i] == a && m->b[i] == b) dup = true;
    if (!dup) {
      if (m->n == m->cap) { m->cap = m->cap ? 2 * m->cap : 4; m->a = xrealloc(m->a, m->cap * sizeof(Level *)); m->b = xrealloc(m->b, m->cap * sizeof(Level *)); }
      m->a[m->n] = a; m->b[m->n] = b; m->n++;
      elimC++; fprintf(elimF, "C\t%s\t%s\t%s\t%s\n", c->name, name_str(via), sa.s, sb.s);
    }
  }
  str_free(&sa); str_free(&sb);
}
static void scanElim(File *f, DeclCtx *c, const int64_t *idxs, int nidx) {
  if (!elimInit) { const char *p = getenv("MLCHECK_LELIM"); if (p) { elimF = fopen(p, "wb"); im_init(&elimMap, 4096); } elimInit = true; }
  if (!elimF || elimExempt(c->name)) return;
  if (f->capex > capDepSeen) { depSeen = xrealloc(depSeen, f->capex * sizeof(int)); memset(depSeen + capDepSeen, 0, (f->capex - capDepSeen) * sizeof(int)); capDepSeen = f->capex; }
  depStamp++;
  ElimCons *mine = NULL;
  int cap = 1024, n = 0; int *st = xmalloc(cap * sizeof(int));
  for (int k = 0; k < nidx; k++) if (idxs[k] >= 0 && idxs[k] < f->nex) st[n++] = (int)idxs[k];
  if (strcmp(c->kind, "thm") == 0 && c->n == 5 && c->l[4]->k == SX_I && c->l[4]->i >= 0 && c->l[4]->i < f->nex) st[n++] = (int)c->l[4]->i;
  while (n > 0) {
    int i = st[--n];
    if (i < 0 || i >= f->nex || !f->ex[i].set || depSeen[i] == depStamp) continue;
    depSeen[i] = depStamp;
    Expr *e = &f->ex[i];
    if (n + 4 > cap) { cap *= 2; st = xrealloc(st, cap * sizeof(int)); }
    switch (e->r) {
      case RJ: st[n++] = e->c; break;
      case RA: case RL: case RP: st[n++] = e->a; st[n++] = e->b; break;
      case RLET: st[n++] = e->a; st[n++] = e->b; st[n++] = e->c; break;
      case RC: {
        CDecl *d = lookup(e->a);
        if (!d || e->b != d->nlps) break;
        size_t m = smark();
        Level **ls = salloc((e->b ? e->b : 1) * sizeof(Level *));
        for (int k = 0; k < e->b; k++) ls[k] = levelAt(f, e->lv[k]);
        if (d->kind == C_REC && d->recInd >= 0) {
          CDecl *I = lookup(d->recInd);
          if (I && I->kind == C_IND && I->isRec && d->nlps == I->nlps + 1) {
            Level *w;
            if (!I->level || lv_isZeroL(I->level)) { w = lv_zero; for (int k = 1; k < e->b; k++) w = lv_max(w, ls[k]); }
            else { LSubst *sb = levelSubst(I->lps, I->nlps, ll_intern(ls + 1, e->b - 1)); w = lv_inst(sb, I->nlps, I->level); }
            elimEmit(c, &mine, e->a, ls[0], w);
          }
        } else {
          uint64_t v;
          if (im_find(&elimMap, (uint64_t)e->a, &v)) {
            ElimCons *o = (ElimCons *)(uintptr_t)v;
            LSubst *sb = levelSubst(d->lps, d->nlps, ll_intern(ls, e->b));
            for (int k = 0; k < o->n; k++) elimEmit(c, &mine, e->a, lv_inst(sb, d->nlps, o->a[k]), lv_inst(sb, d->nlps, o->b[k]));
          }
        }
        srelease(m);
        break;
      }
      default: break;
    }
  }
  free(st);
  if (mine) im_insert(&elimMap, (uint64_t)name_intern(c->name), (uint64_t)(uintptr_t)mine);
  fflush(elimF);
}
/* MLCHECK_LUSES=<file>: per declaration, its level parameters and the constants it uses with level
   arguments (one line: name, p1,p2, then const|l1;l2 per distinct use), for the level instances at
   which a theorem's cone is used */
static FILE *lusesF = NULL; static bool lusesInit = false;
static void writeLevelUses(File *f, DeclCtx *c, const int64_t *idxs, int nidx) {
  if (!lusesInit) { const char *p = getenv("MLCHECK_LUSES"); if (p) lusesF = fopen(p, "wb"); lusesInit = true; }
  if (!lusesF) return;
  if (f->capex > capDepSeen) { depSeen = xrealloc(depSeen, f->capex * sizeof(int)); memset(depSeen + capDepSeen, 0, (f->capex - capDepSeen) * sizeof(int)); capDepSeen = f->capex; }
  depStamp++;
  fprintf(lusesF, "%s\t", c->name);
  for (int k = 0; k < c->nlps; k++) fprintf(lusesF, "%s%s", k ? "," : "", name_str(c->lps[k]));
  IMap seen; im_init(&seen, 256);
  int cap = 1024, n = 0; int *st = xmalloc(cap * sizeof(int));
  for (int k = 0; k < nidx; k++) if (idxs[k] >= 0 && idxs[k] < f->nex) st[n++] = (int)idxs[k];
  if (strcmp(c->kind, "thm") == 0 && c->n == 5 && c->l[4]->k == SX_I && c->l[4]->i >= 0 && c->l[4]->i < f->nex) st[n++] = (int)c->l[4]->i;
  while (n > 0) {
    int i = st[--n];
    if (i < 0 || i >= f->nex || !f->ex[i].set || depSeen[i] == depStamp) continue;
    depSeen[i] = depStamp;
    Expr *e = &f->ex[i];
    if (n + 4 > cap) { cap *= 2; st = xrealloc(st, cap * sizeof(int)); }
    switch (e->r) {
      case RJ: st[n++] = e->c; break;
      case RA: case RL: case RP: st[n++] = e->a; st[n++] = e->b; break;
      case RLET: st[n++] = e->a; st[n++] = e->b; st[n++] = e->c; break;
      case RS: {
        /* a sort: listed as the pseudo constant *, for the style of the level parameters in it */
        Level *sl = levelAt(f, e->a);
        uint64_t key = ((uint64_t)0xFFFFFFFFu << 32) ^ (uint64_t)(uintptr_t)sl, v;
        if (!im_find(&seen, key, &v)) {
          im_insert(&seen, key, 1);
          Str b; str_init(&b); lv_toString(&b, sl);
          fprintf(lusesF, "\t*|%s", b.s);
          str_free(&b);
        }
        break;
      }
      case RC: {
        if (e->b == 0) break;
        size_t m = smark();
        Level **ls = salloc(e->b * sizeof(Level *));
        for (int k = 0; k < e->b; k++) ls[k] = levelAt(f, e->lv[k]);
        LevelList *ll = ll_intern(ls, e->b);
        uint64_t key = ((uint64_t)(uint32_t)e->a << 32) ^ (uint64_t)(uintptr_t)ll, v;
        if (!im_find(&seen, key, &v)) {
          im_insert(&seen, key, 1);
          Str b; str_init(&b);
          for (int k = 0; k < e->b; k++) { if (k) str_add(&b, ";"); lv_toString(&b, ls[k]); }
          fprintf(lusesF, "\t%s|%s", name_str(e->a), b.s);
          str_free(&b);
        }
        srelease(m);
        break;
      }
      default: break;
    }
  }
  free(st); im_free(&seen);
  fputc('\n', lusesF);
}
static void run(File *f, const char *modName, DeclCtx *c, const int64_t *idxs, int nidx) {
  if (getenv("MLCHECK_TRACE")) { printf("    [start] %s\n", c->name); fflush(stdout); }
  { extern bool g_ctrace; const char *e = getenv("MLCHECK_CTRACE_DECL"); if (e) g_ctrace = strcmp(e, c->name) == 0; }
  writeDeps(f, c, idxs, nidx);
  writeLevelUses(f, c, idxs, nidx);
  scanElim(f, c, idxs, nidx);
  double t0 = now_sec();
  g_deadline = t0 + cfg.declTime; g_has_deadline = true;
  cfg.declNodes = 0;
  /* MLCHECK_RL_MONO1=1: structures as subsets of themselves at a higher stage in the first attempt already */
  extern bool rl_mono; static int mono1 = -1; if (mono1 < 0) { const char *e = getenv("MLCHECK_RL_MONO1"); mono1 = e && *e == (char)49; }
  rl_mono = mono1;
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
  /* MLCHECK_RL_ALT=1: heights that do not fit: the declaration again, comparing by definitions first */
  static int alt = -1; if (alt < 0) alt = getenv("MLCHECK_RL_ALT") ? 1 : 0;
  if (alt && rl_on && !g_given && !rlGroup && out == O_OK && nrlAdded == 1 && rlAdded[0]->kind != C_QUOT) {
    extern bool rl_alt, rl_mono;
    /* definitions first; structures as subsets of themselves at a higher stage; both */
    static const struct { bool alt, mono; const char *nm; } ways[] = { {true, false, "definitions first"}, {true, true, "definitions first, structures grow"}, {false, true, "structures grow"}, {false, false, "structures equal"} };
    for (int w = 0; w < 4; w++) {
      Str q; str_init(&q); int bad = rl_solve_timed(NULL, -1, &q); str_free(&q);
      if (rl_late) break;   /* no other way: they have had their time */
      if (!bad) { if (w > 0) printf("    %s: fits, comparing %s (%.2f s)\n", c->name, ways[w - 1].nm, now_sec() - t0); break; }
      nrlAdded = 0; rlStmtMark = -1; rlFile = f;
      certFlush(false); expFlush(false);
      clearEnvCaches(); clearTemp(); clearCaches(); forgetTemp(f); rl_begin();
      g_deadline = now_sec() + cfg.declTime; cfg.declNodes = 0;
      rl_alt = ways[w].alt; rl_mono = ways[w].mono; out = attempt(c, idxs, nidx); rl_alt = false; rl_mono = mono1;
      if (out != O_OK || nrlAdded != 1) {
        /* the first attempt once more: its declaration went with the terms */
        printf("    %s: attempt with %s: not checked\n", c->name, ways[w].nm);
        nrlAdded = 0; rlStmtMark = -1; rlFile = f; certFlush(false); expFlush(false);
        clearEnvCaches(); clearTemp(); clearCaches(); forgetTemp(f); rl_begin();
        g_deadline = now_sec() + 4 * cfg.declTime; cfg.declNodes = 0;
        out = attempt(c, idxs, nidx); break;
      }
    }
  }
  double dt = now_sec() - t0;
  g_has_deadline = false;
  if (rl_on && !rlGroup) { rlFile = f; rl_close(); }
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

/* MLCHECK_NEEDED=<file of names>: definitions, theorems, opaque constants and axioms that are not
   listed are left out (the cone of a theorem by declaration); inductive types are all kept */
static uint8_t *onlySet = NULL; static int capOnly = 0; static bool onlyInit = false; static long onlySkipped = 0;
static bool onlyWanted(const char *kind, const char *name) {
  if (!onlyInit) {
    onlyInit = true;
    const char *p = getenv("MLCHECK_NEEDED");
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
  int id = name_intern(name);
  if (id < capOnly && onlySet[id]) return true;
  onlySkipped++;
  return false;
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
  if ((!g_given || givenNd) && !onlyWanted(c.kind, c.name)) return;
  c.lps = lpsOf(l[2], &c.nlps);
  monoLoad();
  if (!mono_on) { run(f, modName, &c, idxs, nidx); return; }
  /* monomorphic mode: once per instance, under the instance's name */
  int base = name_intern(c.name);
  bool isRec = strcmp(c.kind, "rec") == 0; bool recLarge = false; int indBase = -1;
  if (isRec) {
    /* the inductive type the recursor's name is made from; its number of level parameters tells a large elimination */
    size_t nl = strlen(c.name); size_t p = nl;
    if (!(nl >= 4 && strcmp(c.name + nl - 4, ".rec") == 0)) { while (p > 0 && c.name[p - 1] >= '0' && c.name[p - 1] <= '9') p--; p = p >= 5 && strncmp(c.name + p - 5, ".rec_", 5) == 0 ? p - 5 : 0; } else p = nl - 4;
    if (p > 0) { char *bn = xmalloc(p + 1); memcpy(bn, c.name, p); bn[p] = 0; indBase = name_intern(bn); free(bn); }
    uint64_t v;
    if (indBase >= 0 && im_find(&monoInfos, (uint64_t)indBase, &v)) recLarge = c.nlps == ((MonoInfo *)(uintptr_t)v)->nlps + 1;
  }
  { uint64_t v; if (!im_find(&monoInfos, (uint64_t)base, &v)) { MonoInfo *mi = palloc(sizeof(MonoInfo)); mi->nlps = c.nlps; mi->recLarge = recLarge; mi->arity = 0; im_insert(&monoInfos, (uint64_t)base, (uint64_t)(uintptr_t)mi); } }
  int *lps0 = c.lps; int nlps0 = c.nlps; char *name0 = c.name;
  /* a declaration that waited can be dispatched while another one is being run: its instance is put back after */
  struct { int vals[64], n, nsub; LSubst sub[64]; int ivals[64], in, blk; bool large, esym; Level *elim; char sfx[32]; bool hasSfx; } sv;
  memcpy(sv.vals, monoVals, sizeof monoVals); sv.n = monoN; sv.nsub = monoNsub; sv.esym = mono_elimSym; memcpy(sv.sub, monoSub, sizeof monoSub);
  memcpy(sv.ivals, monoIndVals, sizeof monoIndVals); sv.in = monoIndN; sv.blk = monoBlockBase; sv.large = mono_large; sv.elim = mono_elim;
  memcpy(sv.sfx, monoSfx, sizeof monoSfx); sv.hasSfx = mono_recSuffix == monoSfx;
  MonoInst one = { 1, 0, NULL }; MonoInst *mi = &one; uint64_t v;
  /* a constructor at the instances of its inductive type, used or not: the type needs all of them */
  int instOf = strcmp(c.kind, "ctor") == 0 && l[4]->k != SX_I ? name_intern(sx_str(l[4])) : base;
  if (nlps0 > 0) { if (!im_find(&monoInsts, (uint64_t)instOf, &v)) return; mi = (MonoInst *)(uintptr_t)v; if (mi->k != nlps0 || nlps0 > 64) return; }
  int lpsTmp[64]; int *lpsL = NULL;
  for (int q = 0; q < mi->n; q++) {
    monoN = nlps0; monoNsub = 0; int nL = 0;
    for (int k = 0; k < nlps0; k++) {
      monoVals[k] = mi->vals[(size_t)q * nlps0 + k]; if (monoVals[k] > 2 || (monoVals[k] == 1 && monoTypeStyle(base, k))) monoVals[k] = 2; if (monoNonzero() && (monoVals[k] == 1 || monoTypeStyle(base, k))) monoVals[k] = 2;
      if (monoVals[k] < 2) { monoSub[monoNsub].p = lps0[k]; monoSub[monoNsub].l = numeral(monoVals[k]); monoNsub++; }
      else lpsTmp[nL++] = lps0[k];
    }
    if (nL > 0) { lpsL = palloc(nL * sizeof(int)); memcpy(lpsL, lpsTmp, nL * sizeof(int)); }
    int id = mangleAs(base, monoVals, monoN, recLarge);
    if (lookup(id)) continue;   /* run before (a declaration that waited is dispatched again) */
    monoIndN = 0; monoBlockBase = -1; mono_large = false; mono_elimSym = false; mono_elim = lv_zero; mono_recSuffix = "";
    if (isRec) {
      int o = recLarge ? 1 : 0;
      monoIndN = nlps0 - o; for (int k = 0; k < monoIndN; k++) monoIndVals[k] = monoVals[k + o];
      if (indBase >= 0) monoBlockBase = mangleAs(indBase, monoIndVals, monoIndN, false);
      mono_large = recLarge;
      if (recLarge) {
        mono_elimSym = monoVals[0] == 2;
        mono_elim = mono_elimSym ? lv_param(lps0[0]) : numeral(monoVals[0]);
        snprintf(monoSfx, sizeof monoSfx, "@%d", monoVals[0]); mono_recSuffix = monoSfx;
      }
    }
    c.name = xstrdup(name_str(id)); c.lps = nL ? lpsL : NULL; c.nlps = nL;
    rl_gen++; im_clear(&f->openC);
    run(f, modName, &c, idxs, nidx);
    { uint64_t iv; CDecl *dd = lookup(id);
      if (dd && im_find(&monoInfos, (uint64_t)base, &iv) && !((MonoInfo *)(uintptr_t)iv)->arity) { int k = 0; for (Term *t = dd->ty; t->kind == K_PI; t = t->u.c.b) k++; ((MonoInfo *)(uintptr_t)iv)->arity = k + 1; } }
    c.name = name0; c.lps = lps0; c.nlps = nlps0;
  }
  memcpy(monoVals, sv.vals, sizeof monoVals); monoN = sv.n; monoNsub = sv.nsub; mono_elimSym = sv.esym; memcpy(monoSub, sv.sub, sizeof monoSub);
  memcpy(monoIndVals, sv.ivals, sizeof monoIndVals); monoIndN = sv.in; monoBlockBase = sv.blk; mono_large = sv.large; mono_elim = sv.elim;
  memcpy(monoSfx, sv.sfx, sizeof monoSfx); mono_recSuffix = sv.hasSfx ? monoSfx : "";
}

/* after a declaration: the proof tier dropped past its limit, the environment caches past theirs */
static void maybeClear(File *f) {
  if (rlHold()) return;
  if ((!cfg.keepTerms && (long)tempCount() > cfg.tempLimit) || (long)cacheEntries() > cfg.tempLimit) {
    clearTemp(); clearCaches(); forgetTemp(f); cfg.clears++;
  }
  if ((long)envEntries() > cfg.envCacheLimit || (long)envGenCount() > cfg.envCacheLimit) {
    clearEnvCaches(); clearTemp(); clearCaches(); forgetTemp(f); cfg.envClears++;
  }
  /* MLCHECK_RENUMBER_AT (millions of node ids, default 3000): the ids are given out again from the
     permanent nodes on */
  static long renAt = -1; if (renAt < 0) { const char *e = getenv("MLCHECK_RENUMBER_AT"); renAt = e ? atol(e) : 3000; }
  if ((long)(nodeCounter() / 1000000u) >= renAt && !(rl_on && (rlGroup || rl_nunknowns() > 0))) {
    clearEnvCaches(); clearTemp(); clearCaches(); forgetTemp(f); cfg.envClears++;
    uint32_t before = nodeCounter(); renumberPerm();
    printf("  [node ids renumbered: %u -> %u]\n", before, nodeCounter()); fflush(stdout);
  }
}
static void drain(File *f, const char *modName) {
  if (rl_on && rlGroup) return;   /* not into the unit of an inductive type: after it is closed */
  while (readyHead < nready) {
    Sx *x = ready[readyHead++];
    decl(f, modName, x);
    maybeClear(f);
  }
  nready = readyHead = 0;
}

/* MLCHECK_NPAIR=<dir>: the modules that use ImplAux.DPair over Nat (a tag and its fields), written again with
   ImplAux.NPair for it (its index type is Nat, so it stays in the sort of its fields) */
static IMap npM; static int nmDP[4], nmNP[4], nmPP[4], nmBP[4], nmNat, nmBool;
#define npTag(A) ((A)->kind == K_CONST && ((A)->x == nmNat || (A)->x == nmBool))
#define npName(A) ((A)->x == nmNat ? nmNP : nmBP)
/* a family that does not depend on its variable: the pair is a PProd, which stays in the sort of its parts too */
static Term *npConst(Term *b) {
  Term *w = b->kind == K_LAM ? b : whnf(b);
  return w->kind == K_LAM && !fvs_member(varId(w->u.c.a), w->u.c.b->fvs) ? w->u.c.b : NULL;
}
static Term *npair(Term *t) {
  uint64_t v; if (im_find(&npM, t->id, &v)) return (Term *)(uintptr_t)v;
  Term *r = t;
  switch (t->kind) {
    case K_CONST: for (int k = 0; k < 4; k++) if (t->x == nmDP[k]) r = NULL; if (!r) { r = t; printf("    [npair] %s without its index type\n", name_str(t->x)); } break;
    case K_APP: {
      Term *f = t->u.c.a, *a = t->u.c.b; int k = 4;
      if (f->kind == K_APP && f->u.c.a->kind == K_CONST) {
        Term *h = f->u.c.a, *A = f->u.c.b; for (k = 0; k < 4 && h->x != nmDP[k]; k++) {}
        if (k < 4 && !npTag(A)) { Term *B = npConst(a); if (B) { r = mkApp(mkApp(mkConst(nmPP[k], h->u.ls), npair(A)), npair(B)); break; } }
        k = 4;
      }
      if (f->kind == K_CONST) for (k = 0; k < 4 && f->x != nmDP[k]; k++) {}
      if (k < 4) {
        if (npTag(a)) { r = mkConstL(npName(a)[k], f->u.ls->l + 1, 1); break; }
        r = mkApp(f, npair(a)); break;
      }
      Term *f1 = npair(f), *a1 = npair(a); if (f1 != f || a1 != a) r = mkApp(f1, a1);
      break;
    }
    case K_VAR: if (t->u.c.b || varTy(t)) { Term *y = npair(varTy(t)), *w = t->u.c.b ? npair(t->u.c.b) : NULL; if (y != varTy(t) || w != t->u.c.b) r = mkVar(t->x, y, w); } break;
    case K_LAM: case K_PI: case K_LET: {
      Term *x = npair(t->u.c.a), *b = npair(t->u.c.b);
      if (x != t->u.c.a || b != t->u.c.b) r = t->kind == K_LAM ? mkLam(x, b) : t->kind == K_PI ? mkPi(x, b) : mkLet(x, b);
      break;
    }
    case K_PROJ: {
      Term *e = npair(t->u.pj.e); int st = t->u.pj.s;
      if (st == nmDP[0]) {
        Term *w = whnf(tyOf(t->u.pj.e)), *fam = w->kind == K_APP ? w->u.c.b : w; while (w->kind == K_APP && w->u.c.a->kind == K_APP) w = w->u.c.a;
        if (w->kind != K_APP || w->u.c.a->kind != K_CONST || w->u.c.a->x != nmDP[0]) raise_fail("npair: projection");
        Term *A = whnf(w->u.c.b); if (npTag(A)) st = npName(A)[0]; else if (npConst(fam)) st = nmPP[0];
      }
      if (e != t->u.pj.e || st != t->u.pj.s) r = mkProj(st, t->x, e);
      break;
    }
    default: break;
  }
  im_insert(&npM, t->id, (uint64_t)(uintptr_t)r);
  return r;
}
static void npSx(Sx *x) {
  switch (x->k) {
    case SX_I: fprintf(expOut, "%lld", (long long)x->i); break;
    case SX_S: fprintf(expOut, "\"%.*s\"", x->n, x->s); break;
    case SX_A: fprintf(expOut, "%.*s", x->n, x->s); break;
    default: fputc('(', expOut); for (int k = 0; k < x->n; k++) { if (k) fputc(' ', expOut); npSx(x->l[k]); } fputc(')', expOut);
  }
}
static void npModule(File *f, const char *path, Sx **ds, int n) {
  const char *dir = getenv("MLCHECK_NPAIR"); if (!dir) return;
  static const char *o[4] = {"ImplAux.DPair", "ImplAux.DPair.mk", "ImplAux.DPair.fst", "ImplAux.DPair.snd"}, *w[4] = {"ImplAux.NPair", "ImplAux.NPair.mk", "ImplAux.NPair.fst", "ImplAux.NPair.snd"};
  static const char *pp[4] = {"PProd", "PProd.mk", "PProd.fst", "PProd.snd"};
  static const char *bp[4] = {"ImplAux.BPair", "ImplAux.BPair.mk", "ImplAux.BPair.fst", "ImplAux.BPair.snd"}; nmBool = name_intern("Bool");
  for (int k = 0; k < 4; k++) { nmBP[k] = name_intern(bp[k]); nmPP[k] = name_intern(pp[k]); nmDP[k] = name_intern(o[k]); nmNP[k] = name_intern(w[k]); } nmNat = name_intern("Nat");
  bool any = false;
  for (int i = 0; i < f->nex && !any; i++) if (f->ex[i].set && (f->ex[i].r == RC || f->ex[i].r == RJ)) any = f->ex[i].a == nmDP[0] || f->ex[i].a == nmDP[1];
  if (!any) return;
  expDir = dir; bool on = rl_on; rl_on = true; expFileOpen(path); rl_on = on; expDir = NULL;
  im_init(&npM, 65536);
  for (int q = 0; q < n; q++) {
    Sx *x = ds[q]; Sx **l = x->l;
    if (x->n < 4 || l[3]->k != SX_I) { printf("    [npair] a declaration without a type\n"); continue; }
    char *nm = sx_str(l[1]); bool own = nm && (strcmp(nm, "ImplAux.DPair") == 0 || strncmp(nm, "ImplAux.DPair.", 14) == 0);
    if (nm) { char kd[16]; int kn = l[0]->n < 15 ? l[0]->n : 15; memcpy(kd, l[0]->s, kn); kd[kn] = 0; if (!onlyWanted(kd, nm)) continue; }
    im_clear(&expOpenM);
    #define NP(i) do { Term *t0_ = conv(f, (int)(i), NULL); (i) = expTerm(own ? t0_ : npair(t0_), 0); } while (0)
    Handler hq; if (TRY(hq)) {
    NP(l[3]->i);
    if ((isA(l[0], "def") || isA(l[0], "thm") || isA(l[0], "opaque")) && l[4]->k == SX_I) NP(l[4]->i);
    if (isA(l[0], "rec")) for (int k = 0; k < l[9]->n; k++) NP(l[9]->l[k]->l[2]->i);
    if (getenv("NPDBG")) printf("np %s\n", nm ? nm : "?");
    npSx(x); fputc('\n', expOut);
    try_pop(&hq); } else { if (g_ex != EX_UNKNOWN) rethrow(); printf("    [npair] %s left out: %s unknown\n", nm ? nm : "?", name_str(g_exconst)); }
  }
  im_free(&npM); expFileClose();
}
static int groupCounter = 0;
static bool initDone = false;
/* ---------------- a module of Lean's own export (ndjson.c) ---------------- */
/* As the expounder reads it (its loader.c): the levels and expressions of the module, numbered from 0 in the export's order,
   added to f as those of a module file are; its declarations as items of a module file. "given <export>#<module>" is the
   module with the solved levels of an earlier level file (EXPOUND_LEVELS), any other the module as Lean has it, or as the
   level file of EXPOUND_LEVELS_INPUT has it: what was changed before solving, with Lean's levels */
static Nd *ndOf(const char *path) { Nd *d = nd_open(path); return g_given ? d : nd_input(d); }
int nd_moduleCount(const char *path) { return ndOf(path)->nmods; }
const char *nd_moduleName(const char *path, int k) { return ndOf(path)->mods[k].name; }
/* nd_need, for EXPOUND_THEOREMS, is not used here: MLCHECK_NEEDED is the solver's */
void tc_natOpNeeds(int c, void (*f)(int)) { }
bool stagesOn(void) { return rl_stages(); }
static Sx *sxNew(int k) { Sx *x = malloc_m(sizeof(Sx)); memset(x, 0, sizeof *x); x->k = (uint8_t)k; return x; }
static Sx *sxAtom(const char *s) { Sx *x = sxNew(SX_A); x->s = s; x->n = (int)strlen(s); return x; }
static Sx *sxInt(int64_t i) { Sx *x = sxNew(SX_I); x->i = i; return x; }
static Sx *sxName(int c) { Sx *x = sxNew(SX_S); x->s = name_str(c); x->n = (int)strlen(x->s); return x; }
static Sx *sxList(int n) { Sx *x = sxNew(SX_L); x->n = n; x->l = malloc_m((n ? n : 1) * sizeof(Sx *)); return x; }
typedef struct { Nd *d; File *f; IMap lv, ex; int nlv, nex; uint32_t *todo; int ntodo, captodo; int str[4]; IMap zip, duals; } NdBuild;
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
static bool ndHasValue(const NdDecl *x);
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
/* a given module: its solved form j and Lean's form i of the same term as one, each level the pair of Lean's and the solved
   height, as scripts/given.py makes it. A projection of a proof (implProj) is Lean's again, with the proof from the solved form */
static int ndDual(NdBuild *b, uint32_t lean, uint32_t solved) {
  uint64_t v, key = pair_key(lean, solved); if (im_find(&b->duals, key, &v)) return (int)v;
  int p = ndLevel(b, lean), q = ndLevel(b, solved); Sx x[3] = { ndA("dual"), ndI(p), ndI(q) }; Sx *r[3] = { x, x + 1, x + 2 };
  addLevel(b->f, b->nlv, r, 3); im_insert(&b->duals, key, (uint64_t)b->nlv); return b->nlv++;
}
static int ndZip(NdBuild *b, uint32_t i, uint32_t j) {
  uint64_t v, key = pair_key(i, j); if (im_find(&b->zip, key, &v)) return (int)v;
  Nd *d = b->d; NdExpr e = d->exprs[i], s = d->exprs[j]; Sx x[5]; int r;
  if (e.k != s.k && !(e.k == NE_PROJ && s.k == NE_APP && implNd)) raise_fail("another form than Lean's");
  switch (e.k) {
    case NE_BVAR: if (e.a != s.a) raise_fail("another variable than Lean's"); x[0] = ndA("bvar"); x[1] = ndI(e.a); r = ndAdd(b, x, 2); break;
    case NE_SORT: x[0] = ndA("sort"); x[1] = ndI(ndDual(b, e.a, s.a)); r = ndAdd(b, x, 2); break;
    case NE_CONST: {
      int c = nd_constName(d, e.a), c2 = nd_constName(d, s.a); if (implNd) { c = nd_implName(c); c2 = nd_implName(c2); }
      if (c != c2 || e.c > s.c) raise_fail("another constant than Lean's");
      Sx *ls = sxList((int)s.c); for (uint32_t k = 0; k < s.c; k++) ls->l[k] = sxInt(ndDual(b, k < e.c ? d->us[e.b + k] : 0, d->us[s.b + k]));   /* a seed parameter's: over zero */
      x[0] = ndA("const"); x[1] = ndN(c); x[2] = *ls; r = ndAdd(b, x, 3); break;
    }
    case NE_APP: case NE_LAM: case NE_PI: { int p = ndZip(b, e.a, s.a), q = ndZip(b, e.b, s.b); r = ndTwo(b, e.k == NE_APP ? "app" : e.k == NE_LAM ? "lam" : "pi", p, q); break; }
    case NE_LET: { int p = ndZip(b, e.a, s.a), q = ndZip(b, e.b, s.b), t = ndZip(b, e.c, s.c); x[0] = ndA("let"); x[1] = ndI(p); x[2] = ndI(q); x[3] = ndI(t); x[4] = ndI(0); r = ndAdd(b, x, 5); break; }
    case NE_PROJ: { int p = ndZip(b, e.c, s.k == NE_PROJ ? s.c : s.b); x[0] = ndA("proj"); x[1] = ndN(nd_constName(d, e.a)); x[2] = ndI(e.b); x[3] = ndI(p); r = ndAdd(b, x, 4); break; }
    case NE_NAT: if (e.b != s.b || memcmp(d->text + e.a, d->text + s.a, e.b) != 0) raise_fail("another number than Lean's"); x[0] = ndA("natlit"); x[1] = (Sx){ .k = SX_I, .s = d->text + e.a, .n = (int)e.b }; r = ndAdd(b, x, 2); break;
    default: if (e.b != s.b || memcmp(d->text + e.a, d->text + s.a, e.b) != 0) raise_fail("another string than Lean's"); r = ndString(b, d->text + e.a, e.b);
  }
  im_insert(&b->zip, key, (uint64_t)r); return r;
}
/* the declaration of the name c before it was solved; false: there is none */
static bool ndLean(Nd *d, int c, NdDecl *out) {
  Nd *q = nd_input(d); NdDecl *x = nd_decl(q, "", c); int o; if (!x && implNd) x = nd_decl(q, "Impl.", c);
  if (!x) return false;
  if (!implNd) { *out = *x; return true; }
  return nd_implemented(q, (int)(x - q->decls), out, &o) && o == c;
}
static Sx *ndNames(Nd *d, const uint32_t *v, int n, bool consts) { Sx *l = sxList(n); for (int k = 0; k < n; k++) l->l[k] = sxName(consts ? nd_constName(d, v[k]) : nd_name(d, v[k])); return l; }
static bool ndHasValue(const NdDecl *x) { return x->kind == ND_DEF || x->kind == ND_THM || x->kind == ND_OPAQUE; }
/* for MLCHECK_NPAIR: ImplAux.NPair and BPair, which npair puts in the place of ImplAux.DPair and which the export does not
   have, after DPair and Bool, as scripts/addnpair.py puts them into a module file */
static int npLv(NdBuild *b, const char *k, int a, int c) { Sx x[3] = { ndA(k), ndI(a), ndI(c) }; Sx *r[3] = { x, x + 1, x + 2 }; addLevel(b->f, b->nlv, r, c < 0 ? a < 0 ? 1 : 2 : 3); return b->nlv++; }
static int npPar(NdBuild *b, const char *n) { Sx x[2] = { ndA("param"), { .k = SX_S, .s = n, .n = (int)strlen(n) } }; Sx *r[2] = { x, x + 1 }; addLevel(b->f, b->nlv, r, 2); return b->nlv++; }
static int npCon(NdBuild *b, const char *n, int l) { Sx x[3], *ls = sxList(l >= 0); if (l >= 0) ls->l[0] = sxInt(l); x[0] = ndA("const"); x[1] = (Sx){ .k = SX_S, .s = n, .n = (int)strlen(n) }; x[2] = *ls; return ndAdd(b, x, 3); }
static int npOne(NdBuild *b, const char *k, int a) { Sx x[2] = { ndA(k), ndI(a) }; return ndAdd(b, x, 2); }
static int npProj(NdBuild *b, const char *s, int i, int e) { Sx x[4] = { ndA("proj"), { .k = SX_S, .s = s, .n = (int)strlen(s) }, ndI(i), ndI(e) }; return ndAdd(b, x, 4); }
static Sx *npStr(const char *s) { Sx *x = sxNew(SX_S); x->s = s; x->n = (int)strlen(s); return x; }
static Sx *npItem(const char *kind, const char *name, const char *lp1, const char *lp2, int ty, int n) {
  Sx *s = sxList(n), *lps = sxList(lp2 ? 2 : 1); lps->l[0] = npStr(lp1); if (lp2) lps->l[1] = npStr(lp2);
  s->l[0] = sxAtom(kind); s->l[1] = npStr(name); s->l[2] = lps; s->l[3] = sxInt(ty); return s;
}
static int npTypes(NdBuild *b, const char *const nm[5], const char *index, Sx **out) {
  int v = npPar(b, "v"), u = npPar(b, "u_1"), one = npLv(b, "succ", npLv(b, "zero", -1, -1), -1), V[4]; for (int k = 0; k < 4; k++) V[k] = npOne(b, "bvar", k);
  int N = npCon(b, index, -1), B = ndTwo(b, "pi", N, npOne(b, "sort", v)), T = npCon(b, nm[0], v), mk = npCon(b, nm[1], v);
#define AP(f_, a_) ndTwo(b, "app", f_, a_)
#define PI(a_, b_) ndTwo(b, "pi", a_, b_)
#define LAM(a_, b_) ndTwo(b, "lam", a_, b_)
  int M = PI(AP(T, V[0]), npOne(b, "sort", u)), m = PI(N, PI(AP(V[2], V[0]), AP(V[2], AP(AP(AP(mk, V[3]), V[1]), V[0]))));
  Sx *s = out[0] = npItem("ind", nm[0], "v", NULL, PI(B, npOne(b, "sort", npLv(b, "max", one, v))), 8);
  s->l[4] = sxInt(1); s->l[5] = sxInt(0); s->l[6] = sxList(1); s->l[6]->l[0] = npStr(nm[1]); s->l[7] = sxInt(0);
  s = out[1] = npItem("ctor", nm[1], "v", NULL, PI(B, PI(N, PI(AP(V[1], V[0]), AP(T, V[2])))), 7); s->l[4] = npStr(nm[0]); s->l[5] = sxInt(1); s->l[6] = sxInt(2);
  s = out[2] = npItem("rec", nm[2], "u_1", "v", PI(B, PI(M, PI(m, PI(AP(T, V[2]), AP(V[2], V[0]))))), 10);
  s->l[4] = sxInt(1); s->l[5] = sxInt(0); s->l[6] = sxInt(1); s->l[7] = sxInt(1); s->l[8] = sxInt(0); s->l[9] = sxList(1); Sx *r = s->l[9]->l[0] = sxList(3);
  r->l[0] = npStr(nm[1]); r->l[1] = sxInt(2); r->l[2] = sxInt(LAM(B, LAM(M, LAM(m, LAM(N, LAM(AP(V[3], V[0]), AP(AP(V[2], V[1]), V[0])))))));
  int p0 = npProj(b, nm[0], 0, V[0]), p1 = npProj(b, nm[0], 1, V[0]);
  s = out[3] = npItem("def", nm[3], "v", NULL, PI(B, PI(AP(T, V[0]), N)), 6); s->l[4] = sxInt(LAM(B, LAM(AP(T, V[0]), p0))); s->l[5] = sxAtom("abbrev");
  s = out[4] = npItem("def", nm[4], "v", NULL, PI(B, PI(AP(T, V[0]), AP(V[1], p0))), 6); s->l[4] = sxInt(LAM(B, LAM(AP(T, V[0]), p1))); s->l[5] = sxAtom("abbrev");
#undef AP
#undef PI
#undef LAM
  return 5;
}
static Sx **npAdd(NdBuild *b, Sx **ds, int *n) {
  static const char *const np[5] = { "ImplAux.NPair", "ImplAux.NPair.mk", "ImplAux.NPair.rec", "ImplAux.NPair.fst", "ImplAux.NPair.snd" };
  static const char *const bp[5] = { "ImplAux.BPair", "ImplAux.BPair.mk", "ImplAux.BPair.rec", "ImplAux.BPair.fst", "ImplAux.BPair.snd" };
  int at = -1; bool dp = false;
  for (int q = 0; q < *n; q++) { char *s = sx_str(ds[q]->l[1]); if (strcmp(s, np[0]) == 0) return ds; if (strcmp(s, "ImplAux.DPair.rec") == 0) { dp = true; at = q; } if (dp ? strncmp(s, "Bool.", 5) == 0 && (isA(ds[q]->l[0], "ctor") || isA(ds[q]->l[0], "rec")) : false) at = q; }
  if (!dp) return ds;
  ds = xrealloc(ds, (size_t)(*n + 10) * sizeof(Sx *)); memmove(ds + at + 11, ds + at + 1, (size_t)(*n - at - 1) * sizeof(Sx *));
  npTypes(b, np, "Nat", ds + at + 1); npTypes(b, bp, "Bool", ds + at + 6); *n += 10; return ds;
}
static Sx **exportModule(File *f, const char *path, int *ndecls) {
  Nd *d = ndOf(path); NdModule *m = nd_module(d, path);
  if (!m) raise_fail("the export has no such module");
  NdBuild B; memset(&B, 0, sizeof B); NdBuild *b = &B; b->d = d; b->f = f; b->str[0] = -1; im_init(&b->lv, 256); im_init(&b->ex, 4096);
  implNd = NULL; if (getenv("EXPOUND_IMPLEMENTATIONS")) { implNd = nd_plain(d); nd_projFns(implNd); }
  NdDecl *ds = xmalloc((size_t)(m->n ? m->n : 1) * sizeof(NdDecl)); int *names = xmalloc((size_t)(m->n ? m->n : 1) * sizeof(int)), nd = 0;
  for (int q = 0; q < m->n; q++) {
    if (!implNd) { ds[nd] = d->decls[m->decls[q]]; names[nd] = nd_constName(d, ds[nd].name); nd++; }
    else if (nd_implemented(d, m->decls[q], &ds[nd], &names[nd])) nd++;
  }
  if (g_given) {   /* the numbers of its expressions are then those of the file, not the export's */
    im_init(&b->zip, 4096); im_init(&b->duals, 256); int n = 0;
    for (int q = 0; q < nd; q++) {
      NdDecl *x = &ds[q], o; if (!ndLean(d, names[q], &o)) o = *x;
      Handler h;
      if (TRY(h)) {
        if (o.kind != x->kind || (x->kind == ND_REC && o.nlist != x->nlist)) raise_fail("another kind than Lean's");
        uint32_t ty = (uint32_t)ndZip(b, o.type, x->type), val = x->kind == ND_DEF ? (uint32_t)ndZip(b, o.value, x->value) : ndHasValue(x) ? 0 : x->value;   /* no proofs */
        if (x->kind == ND_REC) { uint32_t *ls = malloc_m((size_t)(3 * x->nlist + 1) * sizeof *ls); memcpy(ls, x->list, (size_t)(3 * x->nlist) * sizeof *ls); for (int k = 0; k < x->nlist; k++) ls[3 * k + 2] = (uint32_t)ndZip(b, o.list[3 * k + 2], x->list[3 * k + 2]); x->list = ls; }
        x->type = ty; x->value = val; ds[n] = *x; names[n++] = names[q]; try_pop(&h);
      } else { if (g_ex != EX_FAIL) rethrow(); printf("    %s: not given: %s\n", name_str(names[q]), g_exmsg ? g_exmsg : ""); }
    }
    nd = n; im_free(&b->zip); im_free(&b->duals);
    im_clear(&b->ex); for (int k = 0; k < b->nex; k++) im_insert(&b->ex, (uint64_t)k, (uint64_t)k);
  } else {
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
  }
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
  if (getenv("MLCHECK_NPAIR")) decls = npAdd(b, decls, &nd);
  im_free(&b->lv); im_free(&b->ex); free(b->todo);
  free(ds); free(names); *ndecls = nd; return decls;
}

void load_module(const char *path, const char *modName) {
  if (!initDone) { im_init(&ctxTab, 4096); im_init(&groupOf, 1024); im_init(&groups, 1024); initDone = true; }
  bool nd = nd_isPath(path); char *buf = NULL; size_t rd = 0;
  /* what the caches and the kept types hold comes from the modules solved before, others in each worker of a parallel run: every module starts without them */
  if (rl_on) { clearEnvCaches(); clearTemp(); clearCaches(); dropTypes(); st_module(); }
  if (!nd) {
  FILE *in = fopen(path, "rb");
  if (!in) { free(g_exmsg); g_exmsg = xstrdup("cannot read"); throw_ex(EX_FAIL + 100); }
  fseek(in, 0, SEEK_END); long sz = ftell(in); fseek(in, 0, SEEK_SET);
  buf = xmalloc(sz + 1); rd = fread(buf, 1, sz, in); fclose(in); buf[rd] = 0;
  if (getenv("MLCHECK_STOP_UNREAD") && (sz < 0 || rd != (size_t)sz)) raise_fail("module file: not read to its end");
  }
  src = buf; srclen = rd; pos = 0;
  File F; memset(&F, 0, sizeof F); File *f = &F;
  if (!expDir) expDir = getenv("MLCHECK_RL_OUT");
  expFileOpen(path);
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
    implNd = NULL; givenNd = nd && g_given;
    if (nd) decls = exportModule(f, path, &ndecls);
    else for (;;) {
      ws();
      if (pos >= srclen && getenv("MLCHECK_STOP_UNREAD")) raise_fail("module file: cut off, no ) at its end");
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
        if (!prevInd) { groupCounter++; if (rl_on && rlGroup) { rlFile = f; rl_close(); drain(f, modName); } }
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
    npModule(f, path, decls, ndecls);
    free(done); free(eager); im_free(&posOf); free(decls);
    try_pop(&h);
  } else {
    free(buf); marena_free(); im_free(&f->openC); free(f->levels); free(f->ex); free(f->tempIdx);
    rethrow();
  }
  rlFile = f; rl_close();
  if (rl_on && readyHead < nready) { drain(f, modName); rlFile = f; rl_close(); }
  if (rl_on) st_facts();
  if (expOut) { printf("  relevelled export: %ld declarations written, %ld left out\n", expWritten, expSkipped); for (int k = 0; k < nleft; k++) printf("  left out: %s\n", name_str(leftName[k])); nleft = 0; expFileClose(); }
  if (rl_on && rl_nunknowns() == 0) {   /* the ids once more, in a run with exports (maybeClear does not come to it) */
    static long at = -1; if (at < 0) { const char *e = getenv("MLCHECK_RENUMBER_AT"); at = e ? atol(e) : 2000; }
    if ((long)(nodeCounter() / 1000000u) >= at) {
      clearEnvCaches(); clearTemp(); clearCaches(); forgetTemp(f); cfg.envClears++;
      uint32_t before = nodeCounter(); renumberPerm();
      printf("  [node ids renumbered: %u -> %u]\n", before, nodeCounter()); fflush(stdout);
    }
  }
  if (rl_on && getenv("MLCHECK_RL_SEEDSTAT")) printf("  unknowns in a type: 0: %ld, 1-2: %ld, 3-5: %ld, 6-10: %ld, 11-20: %ld, 21-50: %ld, 51-200: %ld, more: %ld\n", seedHist[0], seedHist[1], seedHist[2], seedHist[3], seedHist[4], seedHist[5], seedHist[6], seedHist[7]);
  if (rl_on) { extern long rlGuideTried, rlGuideRun; printf("  guided solving: %ld parts failed first, %ld solved again with a guide\n", rlGuideTried, rlGuideRun); }
  if (rl_on && getenv("MLCHECK_RL_POLY")) printf("  height polymorphism: %ld units with seed parameters, %ld where the seeded solution failed\n", rlSeeded, rlSeedFail);
  if (rl_on) { printf("  heights: %ld units, %ld with failing constraints, %ld more with a failing proof only\n", rlUnits, rlBadUnits, rlProofBad); fflush(stdout); }
  /* waiting declarations whose constant never came: failures, newest first */
  for (int k = npending - 1; k >= 0; k--) {
    char msg[4096]; snprintf(msg, sizeof msg, "unknown constant %s", name_str(pending[k].c));
    addResult(pending[k].name, O_FAILED, msg, 0.0);
    free(pending[k].name);
  }
  npending = 0;
  free(buf); marena_free(); im_free(&f->openC); free(f->levels); free(f->ex); free(f->tempIdx);
}
