/* EXPOUND_WRAP=FILE: for each definition checked, its value with every proof argument whose type is not literally the expected one
   replaced by a theorem <def>._wp_<k> of its own, over the free variables, stated with exactly the expected type. The conversion
   between the two types is then made once, in that theorem, and not at every unfolding of the definition. Written as patches of the
   export (wrap.py puts them in):  D name / lines with node numbers %E<k>, %L<k> / V value */
#include "expounder.h"
typedef struct WCtx { Term *v; struct WCtx *up; } WCtx;
static FILE *out; static int on = -1;
static long nE, nL, total;
static KMap memo; static IMap lmemo; static Str buf; static const char *dn; static int *dl, dnl, kAux; static bool bad;
typedef struct { Term *a, *dom; int k; Term **vs; int n; } Aux;
static Aux *aux; static int naux, capaux;
static char **txt; static int *txtN; static uint32_t txtCap, *txU; static bool letHit;   /* the text of nodes made, for sharing */
static void nm(Str *b, const char *s) {
  bool ok = true; for (const char *p = s; *p; p++) if ((unsigned char)*p < 32 || (unsigned char)*p > 126 || *p == '"' || *p == '\\') ok = false;
  if (ok) { str_addf(b, "\"%s\"", s); return; }
  str_add(b, "(u"); for (const char *p = s; *p; p++) str_addf(b, " %d", (unsigned char)*p); str_add(b, ")");
}
static int lev(Level *l) {
  uint64_t v; if (im_find(&lmemo, (uint64_t)l->id, &v)) return (int)v;
  Str b; str_init(&b);
  switch (l->kind) {
    case L_ZERO: str_add(&b, "zero"); break;
    case L_SUCC: { int a = lev(l->a); str_addf(&b, "succ %%L%d", a); break; }
    case L_MAX: { int a = lev(l->a), c = lev(l->b); str_addf(&b, "max %%L%d %%L%d", a, c); break; }
    case L_IMAX: { int a = lev(l->a), c = lev(l->b); str_addf(&b, "imax %%L%d %%L%d", a, c); break; }
    default: str_add(&b, "param "); nm(&b, name_str(l->p));
  }
  str_addf(&buf, "(L %%L%ld %s)\n", nL, b.s); str_free(&b); im_insert(&lmemo, (uint64_t)l->id, nL); return (int)nL++;
}
static int put(Str *b) {
  uint32_t h = 5381; for (size_t i = 0; i < b->n; i++) h = h * 33 + (unsigned char)b->s[i];
  for (h &= txtCap - 1; txt[h]; h = (h + 1) & (txtCap - 1)) if (!strcmp(txt[h], b->s)) { str_free(b); return txtN[h]; }
  if (nE * 2 > (long)txtCap) { bad = true; str_free(b); return 0; }
  txt[h] = xstrdup(b->s); txtN[h] = (int)nE; txU[nE] = h;
  str_addf(&buf, "(E %%E%ld %s)\n", nE, b->s); str_free(b); return (int)nE++;
}
static int put2(const char *r, int a, int c) { Str b; str_init(&b); str_addf(&b, "%s %%E%d %%E%d", r, a, c); return put(&b); }
static int at(WCtx *c, int32_t i) { int k = 0; for (; c; c = c->up, k++) if (varId(c->v) == i) return k; return -1; }
static WCtx *find(WCtx *c, int32_t i) { for (; c; c = c->up) if (varId(c->v) == i) return c; return NULL; }
/* the variables of ids i with those of their types, in the order of the context (outermost first) */
static bool close1(WCtx *c, const Fvs *s, Term **vs, int *n) {
  for (int k = 0; k < fvs_len(s); k++) {
    WCtx *x = find(c, s->v[k]); if (!x) return false; if (x->v->u.c.b) { letHit = true; return false; }
    bool have = false; for (int j = 0; j < *n; j++) if (vs[j] == x->v) have = true;
    if (have) continue;
    if (!close1(x->up, varTy(x->v)->fvs, vs, n)) return false;
    if (*n >= 200) return false;
    vs[(*n)++] = x->v;
  }
  return true;
}
static int pr(Term *t, WCtx *c);
static int bv(int i) { Str b; str_init(&b); str_addf(&b, "bvar %d", i); return put(&b); }
static int cst(const char *n, Level **ls, int k) {
  int *q = xmalloc((k + 1) * sizeof(int)); for (int j = 0; j < k; j++) q[j] = lev(ls[j]);
  Str b; str_init(&b); str_add(&b, "const "); nm(&b, n); str_add(&b, " ("); for (int j = 0; j < k; j++) str_addf(&b, "%s%%L%d", j ? " " : "", q[j]); str_add(&b, ")");
  free(q); return put(&b);
}
static int arg(Term *f, Term *a, WCtx *c) {
  Term *w = whnf(tyOf(f)); if (w->kind != K_PI) return pr(a, c);
  Term *dom = varTy(w->u.c.a);
  if (dom == tyOf(a) || !isProp(dom)) return pr(a, c);
  int k = 0; for (; k < naux; k++) if (aux[k].a == a && aux[k].dom == dom) break;
  if (k == naux) {
    Term *vs[256]; int n = 0;
    if (!close1(c, a->fvs, vs, &n) || !close1(c, dom->fvs, vs, &n)) return pr(a, c);
    /* in the order of the context, so that each comes after those its type has */
    int d[256]; for (int j = 0; j < n; j++) d[j] = at(c, varId(vs[j]));
    for (int i = 1; i < n; i++) for (int j = i; j && d[j - 1] < d[j]; j--) { int x = d[j]; d[j] = d[j - 1]; d[j - 1] = x; Term *y = vs[j]; vs[j] = vs[j - 1]; vs[j - 1] = y; }
    WCtx cs[256]; WCtx *q = NULL; for (int j = 0; j < n; j++) { cs[j].v = vs[j]; cs[j].up = q; q = &cs[j]; }
    int ty = pr(dom, q), pf = pr(a, q);
    for (int j = n - 1; j >= 0; j--) { int vt = pr(varTy(vs[j]), cs[j].up); ty = put2("pi", vt, ty); pf = put2("lam", vt, pf); }
    if (bad) return 0;
    char name[2048]; snprintf(name, sizeof name, "%s._wp_%d", dn, kAux);
    str_add(&buf, "(thm "); nm(&buf, name); str_add(&buf, " ("); for (int j = 0; j < dnl; j++) { if (j) str_add(&buf, " "); nm(&buf, name_str(dl[j])); }
    str_addf(&buf, ") %%E%d %%E%d)\n", ty, pf);
    if (naux == capaux) { capaux = capaux ? 2 * capaux : 64; aux = xrealloc(aux, capaux * sizeof(Aux)); }
    k = naux++; aux[k].a = a; aux[k].dom = dom; aux[k].k = kAux++; aux[k].n = n; aux[k].vs = xmalloc((n + 1) * sizeof(Term *)); memcpy(aux[k].vs, vs, n * sizeof(Term *));
  }
  char name[2048]; snprintf(name, sizeof name, "%s._wp_%d", dn, aux[k].k);
  Level **ls = xmalloc((dnl + 1) * sizeof(Level *)); for (int j = 0; j < dnl; j++) ls[j] = lv_param(dl[j]);
  int r = cst(name, ls, dnl); free(ls);
  for (int j = 0; j < aux[k].n; j++) { int i = at(c, varId(aux[k].vs[j])); if (i < 0) { bad = true; return 0; } r = put2("app", r, bv(i)); }
  return r;
}
static int pr(Term *t, WCtx *c) {
  if (bad) return 0;
  tick();
  uint64_t h = 1469598103934665603ULL, v; for (int k = 0; k < fvs_len(t->fvs); k++) h = mix64(h ^ (uint64_t)(uint32_t)at(c, t->fvs->v[k])) + t->fvs->v[k];
  if (km_find(&memo, t->id, h, &v)) return (int)v;
  int r = 0; Str b;
  switch (t->kind) {
    case K_SORT: { int l = lev(t->u.l); str_init(&b); str_addf(&b, "sort %%L%d", l); r = put(&b); break; }
    case K_CONST: r = cst(name_str(t->x), t->u.ls->l, t->u.ls->n); break;
    case K_VAR: { int i = at(c, varId(t)); if (i < 0) bad = true; r = bv(i); break; }
    case K_APP: { int f = pr(t->u.c.a, c), a = arg(t->u.c.a, t->u.c.b, c); r = put2("app", f, a); break; }
    case K_LAM: case K_PI: { int a = pr(varTy(t->u.c.a), c); WCtx q = { t->u.c.a, c }; int d = pr(t->u.c.b, &q); r = put2(t->kind == K_LAM ? "lam" : "pi", a, d); break; }
    case K_LET: { int a = pr(varTy(t->u.c.a), c), e = pr(varVal(t->u.c.a), c); WCtx q = { t->u.c.a, c }; int d = pr(t->u.c.b, &q); str_init(&b); str_addf(&b, "let %%E%d %%E%d %%E%d 0", a, e, d); r = put(&b); break; }
    case K_LIT: { char *s = mpz_get_str(NULL, 10, t->u.n); str_init(&b); str_addf(&b, "natlit %s", s); free(s); r = put(&b); break; }
    case K_PROJ: { int e = pr(t->u.pj.e, c); str_init(&b); str_add(&b, "proj "); nm(&b, name_str(t->u.pj.s)); str_addf(&b, " %d %%E%d", t->x, e); r = put(&b); break; }
  }
  km_insert(&memo, t->id, h, r);
  return r;
}
/* t with its lets put in: a proof under a let can depend on the value, so that its theorem cannot be over the variable */
static IMap zm;
static Term *zeta(Term *t) {
  uint64_t v; tick();
  if (im_find(&zm, (uint64_t)t->id, &v)) return (Term *)(uintptr_t)v;
  Term *r = t;
  switch (t->kind) {
    case K_APP: r = mkApp(zeta(t->u.c.a), zeta(t->u.c.b)); break;
    case K_PROJ: r = mkProj(t->u.pj.s, t->x, zeta(t->u.pj.e)); break;
    case K_LET: r = zeta(inst1(t->u.c.b, t->u.c.a, varVal(t->u.c.a))); break;
    case K_LAM: case K_PI: {
      Term *x = t->u.c.a, *ty = zeta(varTy(x)), *b = t->u.c.b;
      if (ty != varTy(x)) { Term *y = mkVar(varId(x), ty, NULL); b = inst1(b, x, y); x = y; }
      b = zeta(b); r = t->kind == K_LAM ? mkLam(x, b) : mkPi(x, b); break;
    }
    default: break;
  }
  im_insert(&zm, (uint64_t)t->id, (uint64_t)(uintptr_t)r); return r;
}
static int kFirst;
static void start(void) {
  kAux = kFirst; bad = letHit = false; nL = 0; for (int k = 0; k < naux; k++) free(aux[k].vs); naux = 0; km_clear(&memo); im_clear(&lmemo); str_free(&buf); str_init(&buf);
  for (long i = 0; i < nE; i++) { free(txt[txU[i]]); txt[txU[i]] = NULL; }
  nE = 0;
}
void wrap_def(const char *name, int *lps, int nlps, Term *value) {
  if (on < 0) { const char *p = getenv("EXPOUND_WRAP"); on = p != NULL; if (on) { out = fopen(p, "wb"); km_init(&memo, 4096); im_init(&lmemo, 256); txtCap = 1 << 22; txt = xcalloc(txtCap, sizeof *txt); txtN = xcalloc(txtCap, sizeof *txtN); txU = xcalloc(txtCap, sizeof *txU); } }
  if (!on || !strncmp(name, "Impl", 4)) return;
  dn = name; dl = lps; dnl = nlps;
  /* a further round: the numbers after those of the theorems it has */
  for (kFirst = 0;; kFirst++) { char q[2048]; snprintf(q, sizeof q, "%s._wp_%d", dn, kFirst); if (!lookup(name_intern(q))) break; }
  start(); int r = pr(value, NULL);
  if (letHit) { if (!zm.cap) im_init(&zm, 256); im_clear(&zm); start(); r = pr(zeta(value), NULL); printf("  wrap: %s without its lets, %d theorems\n", name, naux); }
  if (!bad && naux) { fprintf(out, "D %s\n%sV %d\n", name, buf.s, r); fflush(out); total += naux; }
  if (bad) printf("  wrap: %s left as it is\n", name);
  start();
}