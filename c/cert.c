/* Certificates (cert.sml): how each declaration was checked, as facts with rules and premises.
   The format is described at the top of ../cert.sml. */
#include "mlc.h"

bool cert_on = false;
bool g_ctrace = false;   /* MLCHECK_CTRACE=1: facts and links printed as made (debugging) */
static FILE *out = NULL;

enum { F_EQ, F_TY };
typedef struct {
  uint8_t kind;
  const char *rule;
  Term *lhs, *rhs;
  int *prem; int nprem;
  Term **aux; int naux;
  int *nums; int nnums;
} Fact;

static Fact *facts = NULL; static Fvs **hyps = NULL; static uint8_t *writtenF = NULL;
static int nFacts = 0, capFacts = 0;
static IMap eqF, tyF, linkF, reflF, symF, writtenT, writtenL, doneDecls;
static long missing = 0, missingShown = 0, written = 0, reused = 0, transReused = 0;
long cert_skipped = 0;
static long lOff = 0, tOff = 0, fOff = 0;

static const char *R_REFL = "refl", *R_SYM = "sym", *R_TRANS = "trans", *R_MISSING = "missing";

void iv_push(IVec *v, int x) {
  if (v->n == v->cap) {
    int nc = v->cap ? 2 * v->cap : 8; int *nv = salloc(nc * sizeof(int));
    if (v->n) memcpy(nv, v->v, v->n * sizeof(int));
    v->v = nv; v->cap = nc;
  }
  v->v[v->n++] = x;
}

bool cert_isDone(const char *name) {
  return cert_on && im_find(&doneDecls, (uint64_t)name_intern(name), NULL);
}
static inline uint64_t key(Term *a, Term *b) { return pair_key(a->id, b->id); }
static inline Fact *fact(int i) { return &facts[i]; }

/* the variables the rule of a fact binds */
static Fvs *hypsOf(const Fact *f) {
  Fvs *h = NULL;
  for (int k = 0; k < f->nprem; k++) h = fvs_union(hyps[f->prem[k]], h);
  if (f->kind == F_EQ && (strcmp(f->rule, "binder") == 0 || strcmp(f->rule, "eta") == 0)) {
    for (int k = 0; k < f->naux; k++) h = fvs_remove(varId(f->aux[k]), h);
  } else if (f->kind == F_TY && (strcmp(f->rule, "lam") == 0 || strcmp(f->rule, "pi") == 0 || strcmp(f->rule, "let") == 0)) {
    Term *l = f->lhs;
    if (l->kind == K_LAM || l->kind == K_PI || l->kind == K_LET) h = fvs_remove(varId(l->u.c.a), h);
  }
  return fvs_union(fvs_union(f->lhs->fvs, f->rhs->fvs), h);
}

static int fnew(int kind, const char *rule, Term *lhs, Term *rhs, const int *prem, int np, Term **aux, int naux, const int *nums, int nnums) {
  nFacts++;
  if (g_ctrace) {
    printf("NEW %d %s %u %u ", nFacts, rule, lhs->id, rhs->id);
    for (int k = 0; k < np; k++) printf(k ? ",%d" : "%d", prem[k]);
    printf("\n");
  }
  if (nFacts >= capFacts) {
    int nc = capFacts ? 2 * capFacts : 65536;
    facts = xrealloc(facts, nc * sizeof(Fact)); hyps = xrealloc(hyps, nc * sizeof(Fvs *));
    writtenF = xrealloc(writtenF, nc); memset(writtenF + capFacts, 0, nc - capFacts);
    capFacts = nc;
  }
  Fact *f = &facts[nFacts];
  f->kind = kind; f->rule = rule; f->lhs = lhs; f->rhs = rhs;
  f->nprem = np; f->prem = np ? palloc(np * sizeof(int)) : NULL; if (np) memcpy(f->prem, prem, np * sizeof(int));
  f->naux = naux; f->aux = naux ? palloc(naux * sizeof(Term *)) : NULL; if (naux) memcpy(f->aux, aux, naux * sizeof(Term *));
  f->nnums = nnums; f->nums = nnums ? palloc(nnums * sizeof(int)) : NULL; if (nnums) memcpy(f->nums, nums, nnums * sizeof(int));
  {
    size_t m = smark(); bool was = g_fvs_scratch; g_fvs_scratch = true;
    Fvs *h = hypsOf(f);
    g_fvs_scratch = was;
    bool shared = h == NULL || h == lhs->fvs || h == rhs->fvs;
    for (int k = 0; k < np && !shared; k++) shared = h == hyps[prem[k]];
    hyps[nFacts] = shared ? h : fvs_copy(h);
    srelease(m);
  }
  if (kind == F_EQ) im_update(&eqF, key(lhs, rhs), nFacts);
  else im_update(&tyF, lhs->id, nFacts);
  return nFacts;
}

int cert_refl(Term *t) {
  uint64_t v;
  if (im_find(&reflF, t->id, &v)) return (int)v;
  int i = fnew(F_EQ, R_REFL, t, t, NULL, 0, NULL, 0, NULL, 0);
  im_insert(&reflF, t->id, i);
  return i;
}
static bool isRefl(int i) { return facts[i].rule == R_REFL; }

int cert_sym(int i) {
  if (isRefl(i)) return i;
  uint64_t v;
  if (im_find(&symF, i, &v)) return (int)v;
  Fact *f = fact(i);
  int j = f->rule == R_SYM ? f->prem[0] : fnew(F_EQ, R_SYM, f->rhs, f->lhs, &i, 1, NULL, 0, NULL, 0);
  im_insert(&symF, i, j);
  return j;
}

int cert_miss(const char *rule, Term *a, Term *b) {
  missing++;
  if (missingShown < 20) {
    missingShown++;
    char *x = term_str(5, a), *y = term_str(5, b);
    printf("    [cert] no fact for %s: %s  ==  %s\n", rule, x, y);
    free(x); free(y);
  }
  return fnew(strcmp(rule, "type") == 0 ? F_TY : F_EQ, R_MISSING, a, b, NULL, 0, NULL, 0, NULL, 0);
}

bool cert_find(Term *a, Term *b, int *out) {
  if (a == b) { *out = cert_refl(a); return true; }
  uint64_t v;
  if (im_find(&eqF, key(a, b), &v)) { *out = (int)v; return true; }
  if (im_find(&eqF, key(b, a), &v)) { *out = cert_sym((int)v); return true; }
  return false;
}
int cert_get(Term *a, Term *b) { int i; if (cert_find(a, b, &i)) return i; return cert_miss("equation", a, b); }

int cert_trans(const int *l, int n) {
  if (n == 0) raise_fail("Cert.trans");
  size_t m = smark();
  int *l2 = salloc(n * sizeof(int)); int k = 0;
  for (int i = 0; i < n; i++) if (!isRefl(l[i])) l2[k++] = l[i];
  int r;
  if (k == 0) r = l[0];
  else if (k == 1) r = l2[0];
  else {
    Term *a = facts[l2[0]].lhs, *c = facts[l2[k - 1]].rhs;
    if (a == c) r = cert_refl(a);
    else {
      Fact f; f.kind = F_EQ; f.rule = R_TRANS; f.lhs = a; f.rhs = c; f.prem = l2; f.nprem = k;
      f.aux = NULL; f.naux = 0; f.nums = NULL; f.nnums = 0;
      uint64_t v;
      bool reuse = false;
      if (im_find(&eqF, key(a, c), &v)) {
        size_t m2 = smark(); bool was = g_fvs_scratch; g_fvs_scratch = true;
        reuse = fvs_subset(hyps[v], hypsOf(&f));
        g_fvs_scratch = was; srelease(m2);
      }
      if (reuse) { transReused++; r = (int)v; }
      else r = fnew(F_EQ, R_TRANS, a, c, l2, k, NULL, 0, NULL, 0);
    }
  }
  srelease(m);
  return r;
}
int cert_chain(Term **l, int n) {
  if (n <= 1) return cert_refl(l[0]);
  size_t m = smark();
  int *ps = salloc((n - 1) * sizeof(int));
  for (int i = 0; i + 1 < n; i++) ps[i] = cert_get(l[i], l[i + 1]);
  int r = cert_trans(ps, n - 1);
  srelease(m);
  return r;
}

int cert_eq(const char *rule, Term *a, Term *b, const int *prem, int np, Term **aux, int naux, const int *nums, int nnums) {
  if (a == b) return cert_refl(a);
  return fnew(F_EQ, rule, a, b, prem, np, aux, naux, nums, nnums);
}
void cert_typing(const char *rule, Term *t, Term *ty, const int *prem, int np) {
  fnew(F_TY, rule, t, ty, prem, np, NULL, 0, NULL, 0);
}
bool cert_tyKnown(Term *t, int *out) {
  uint64_t v; if (im_find(&tyF, t->id, &v)) { *out = (int)v; return true; } return false;
}
void cert_via(Term *a, Term *b, Term *a1, Term *b1) {
  if (cert_on && a != b) {
    int l[3]; l[0] = cert_get(a, a1); l[1] = cert_get(a1, b1); l[2] = cert_get(b1, b);
    cert_trans(l, 3);
  }
}

/* union-find: the fact x == representative, along the links. The fact for a node is kept with
   the representative it reaches and the link it starts with (pathM), and extended from the old
   representative when that has moved (cert.sml, path) */
typedef struct { int l; uint32_t rep; int f; } PathE;
static IMap pathM;                     /* node -> index in pathE */
static PathE *pathE = NULL; static int npathE = 0, cappathE = 0;
static void pathM_update(uint32_t x, int l, uint32_t rep, int f) {
  uint64_t v;
  if (im_find(&pathM, x, &v)) { pathE[v].l = l; pathE[v].rep = rep; pathE[v].f = f; return; }
  if (npathE == cappathE) { cappathE = cappathE ? 2 * cappathE : 4096; pathE = xrealloc(pathE, cappathE * sizeof(PathE)); }
  pathE[npathE].l = l; pathE[npathE].rep = rep; pathE[npathE].f = f;
  im_update(&pathM, x, npathE); npathE++;
}
static bool above(uint32_t y, uint32_t r, ParentFn parentOf) {
  uint32_t q;
  for (;;) { if (y == r) return true; if (!parentOf(y, &q)) return false; y = q; }
}
static int path_from(Term *t, uint32_t x, uint32_t rep, ParentFn parentOf);
static int path_compute(Term *t, uint32_t x, uint32_t p, int l, uint32_t rep, ParentFn parentOf) {
  int f;
  if (p == rep) f = l;
  else { int ls[2]; ls[0] = l; ls[1] = path_from(t, p, rep, parentOf); f = cert_trans(ls, 2); }
  pathM_update(x, l, rep, f);
  return f;
}
static int path_from(Term *t, uint32_t x, uint32_t rep, ParentFn parentOf) {
  uint32_t p; uint64_t lv, mv;
  bool hp = parentOf(x, &p), hl = im_find(&linkF, x, &lv);
  if (hp && hl) {
    int l = (int)lv;
    if (im_find(&pathM, x, &mv)) {
      PathE e = pathE[mv];
      if (e.l != l) return path_compute(t, x, p, l, rep, parentOf);
      if (e.rep == rep) return e.f;
      if (above(p, e.rep, parentOf)) {
        int ls[2]; ls[0] = e.f; ls[1] = path_from(t, e.rep, rep, parentOf);
        int f2 = cert_trans(ls, 2);
        pathM_update(x, l, rep, f2);
        return f2;
      }
      return path_compute(t, x, p, l, rep, parentOf);
    }
    return path_compute(t, x, p, l, rep, parentOf);
  }
  if (hp) return cert_miss("union-find link", t, t);
  return cert_refl(t);
}
static int path(Term *t, ParentFn parentOf) {
  uint32_t x = t->id, rep = x, q;
  while (parentOf(rep, &q)) rep = q;
  if (rep == x) return cert_refl(t);
  return path_from(t, x, rep, parentOf);
}
void cert_link(uint32_t a, Term *t, Term *s, ParentFn parentOf) {
  if (!cert_on) return;
  if (g_ctrace) printf("LINK %u %u %u\n", a, t->id, s->id);
  int l[3];
  l[0] = cert_sym(path(t, parentOf));
  l[1] = cert_get(t, s);
  l[2] = path(s, parentOf);
  im_update(&linkF, a, cert_trans(l, 3));
}
static Fvs *pathHyps(Term *t, ParentFn parentOf) {
  Fvs *acc = NULL; uint32_t x = t->id, p; uint64_t i;
  while (parentOf(x, &p) && im_find(&linkF, x, &i)) { acc = fvs_union(hyps[i], acc); x = p; }
  return acc;
}
/* repAll's path compression in ufC: the link fact of x becomes x == p's parent (cert.sml compress) */
void cert_compress(uint32_t x, uint32_t p) {
  uint64_t a, b;
  if (!cert_on) return;
  if (im_find(&linkF, x, &a) && im_find(&linkF, p, &b)) {
    int l[2]; l[0] = (int)a; l[1] = (int)b;
    im_update(&linkF, x, (uint64_t)cert_trans(l, 2));
  }
}

bool cert_sameClass(Term *t, Term *s, ParentFn parentOf) {
  if (!cert_on) return true;
  if (g_ctrace) printf("SAME %u %u\n", t->id, s->id);
  size_t m = smark(); bool was = g_fvs_scratch; g_fvs_scratch = true;
  Fvs *h = fvs_union(pathHyps(t, parentOf), pathHyps(s, parentOf));
  bool sub = fvs_subset(h, fvs_union(t->fvs, s->fvs));
  g_fvs_scratch = was; srelease(m);
  if (!sub) return false;
  int l[2]; l[0] = path(t, parentOf); l[1] = cert_sym(path(s, parentOf));
  cert_trans(l, 2);
  return true;
}

/* ---------------- output ---------------- */
static void pr(const char *s) { if (out) fputs(s, out); }
static void prnum(long x) { if (x < 0) fprintf(out, "~%ld", -x); else fprintf(out, "%ld", x); }
static void level(Level *l) {
  if (im_find(&writtenL, l->id, NULL)) return;
  switch (l->kind) {
    case L_SUCC: level(l->a); break;
    case L_MAX: case L_IMAX: level(l->a); level(l->b); break;
    default: break;
  }
  im_insert(&writtenL, l->id, 1);
  if (!out) return;
  fprintf(out, "(l %ld ", l->id + lOff);
  switch (l->kind) {
    case L_ZERO: pr("zero"); break;
    case L_SUCC: fprintf(out, "succ %ld", l->a->id + lOff); break;
    case L_MAX: fprintf(out, "max %ld %ld", l->a->id + lOff, l->b->id + lOff); break;
    case L_IMAX: fprintf(out, "imax %ld %ld", l->a->id + lOff, l->b->id + lOff); break;
    default: fprintf(out, "param \"%s\"", name_str(l->p));
  }
  pr(")\n");
}
static inline long tidS(Term *t) { return (long)t->id + tOff; }
static void term(Term *t) {
  if (im_find(&writtenT, t->id, NULL)) return;
  im_insert(&writtenT, t->id, 1);
  Term *cs[2]; int n = children(t, cs);
  for (int i = 0; i < n; i++) term(cs[i]);
  if (t->kind == K_SORT) level(t->u.l);
  if (t->kind == K_CONST) for (int i = 0; i < t->u.ls->n; i++) level(t->u.ls->l[i]);
  if (!out) return;
  fprintf(out, "(t %ld ", tidS(t));
  switch (t->kind) {
    case K_SORT: fprintf(out, "sort %ld", t->u.l->id + lOff); break;
    case K_CONST:
      fprintf(out, "const \"%s\" (", name_str(t->x));
      for (int i = 0; i < t->u.ls->n; i++) fprintf(out, i ? " %ld" : "%ld", t->u.ls->l[i]->id + lOff);
      pr(")"); break;
    case K_VAR:
      pr("var "); prnum(t->x); fprintf(out, " %ld", tidS(t->u.c.a));
      if (t->u.c.b) fprintf(out, " %ld", tidS(t->u.c.b));
      break;
    case K_APP: fprintf(out, "app %ld %ld", tidS(t->u.c.a), tidS(t->u.c.b)); break;
    case K_LAM: fprintf(out, "lam %ld %ld", tidS(t->u.c.a), tidS(t->u.c.b)); break;
    case K_PI: fprintf(out, "pi %ld %ld", tidS(t->u.c.a), tidS(t->u.c.b)); break;
    case K_LET: fprintf(out, "let %ld %ld", tidS(t->u.c.a), tidS(t->u.c.b)); break;
    case K_LIT: pr("lit "); mpz_out_str(out, 10, t->u.n); break;
    case K_PROJ: fprintf(out, "proj \"%s\" %d %ld", name_str(t->u.pj.s), t->x, tidS(t->u.pj.e)); break;
  }
  pr(")\n");
}

/* the facts reachable from i0 not yet written, premises first; an explicit stack */
static void writeFact(int i0) {
  if (writtenF[i0]) reused++;
  size_t cap = 1024, n = 0;
  int *st = xmalloc(cap * sizeof(int));   /* entries: 2*i + expanded */
  st[n++] = 2 * i0;
  while (n > 0) {
    int e = st[--n]; int i = e >> 1; bool expanded = e & 1;
    if (writtenF[i]) continue;
    Fact *f = fact(i);
    if (expanded) {
      term(f->lhs); term(f->rhs);
      for (int k = 0; k < f->naux; k++) term(f->aux[k]);
      writtenF[i] = 1; written++;
      if (out) {
        fprintf(out, "(%s %ld %s %ld %ld (", f->kind == F_EQ ? "e" : "y", i + fOff, f->rule, tidS(f->lhs), tidS(f->rhs));
        for (int k = 0; k < f->nprem; k++) fprintf(out, k ? " %ld" : "%ld", f->prem[k] + fOff);
        pr(") (");
        for (int k = 0; k < f->naux; k++) fprintf(out, k ? " %ld" : "%ld", tidS(f->aux[k]));
        pr(") (");
        for (int k = 0; k < f->nnums; k++) fprintf(out, k ? " %d" : "%d", f->nums[k]);
        pr("))\n");
      }
    } else {
      /* (i, true) below the unwritten premises, the first premise on top */
      if (n + f->nprem + 1 > cap) { while (n + f->nprem + 1 > cap) cap *= 2; st = xrealloc(st, cap * sizeof(int)); }
      st[n++] = 2 * i + 1;
      for (int k = f->nprem - 1; k >= 0; k--) if (!writtenF[f->prem[k]]) st[n++] = 2 * f->prem[k];
    }
  }
  free(st);
}

void cert_decl(const char *name, const char *kind, const int *lps, int nlps, Term *ty, Term *value, const int *roots, int nroots) {
  if (!cert_on) return;
  for (int k = 0; k < nroots; k++) writeFact(roots[k]);
  term(ty); if (value) term(value);
  fprintf(out, "(d \"%s\" %s (", name, kind);
  for (int k = 0; k < nlps; k++) fprintf(out, k ? " \"%s\"" : "\"%s\"", name_str(lps[k]));
  fprintf(out, ") %ld", tidS(ty));
  if (value) fprintf(out, " %ld", tidS(value));
  pr(" (");
  for (int k = 0; k < nroots; k++) fprintf(out, k ? " %ld" : "%ld", roots[k] + fOff);
  pr("))\n");
}

/* a certificate to append to: its declarations, and the numbers past its own */
static long numAt(const char *l, size_t i) {
  long n = 0; bool any = false;
  while (l[i] >= '0' && l[i] <= '9') { n = n * 10 + (l[i] - '0'); i++; any = true; }
  return any ? n : 0;
}
static void bump(long *r, long n) { if (n >= *r) *r = n + 1; }
static void scan(const char *path) {
  FILE *in = fopen(path, "rb");
  if (!in) return;
  size_t cap = 1 << 16; char *line = xmalloc(cap);
  for (;;) {
    size_t n = 0; int c;
    while ((c = fgetc(in)) != EOF) {
      if (n + 2 > cap) { cap *= 2; line = xrealloc(line, cap); }
      line[n++] = (char)c;
      if (c == '\n') break;
    }
    if (n == 0 && c == EOF) break;
    line[n] = 0;
    if (strncmp(line, "(l ", 3) == 0) bump(&lOff, numAt(line, 3));
    else if (strncmp(line, "(t ", 3) == 0) bump(&tOff, numAt(line, 3));
    else if (strncmp(line, "(e ", 3) == 0 || strncmp(line, "(y ", 3) == 0) bump(&fOff, numAt(line, 3));
    else if (strncmp(line, "(d \"", 4) == 0) {
      char *q = strchr(line + 4, '"');
      size_t len = q ? (size_t)(q - (line + 4)) : strlen(line + 4);
      im_update(&doneDecls, (uint64_t)name_intern_n(line + 4, len), 1);
    }
    if (c == EOF) break;
  }
  free(line); fclose(in);
}

/* MLCHECK_CERT_BASE=<certificate> (run.sh sets it with MLCHECK_CERT_REUSE=1): its declarations
   are done and its numbers taken; this run's records go to MLCHECK_CERT, which run.sh then
   appends to the base */
void cert_open(const char *path) {
  im_init(&eqF, 4096); im_init(&tyF, 4096); im_init(&linkF, 4096); im_init(&reflF, 4096);
  im_init(&symF, 4096); im_init(&writtenT, 4096); im_init(&writtenL, 1024); im_init(&doneDecls, 1024);
  im_init(&pathM, 4096);
  cert_on = true;
  const char *base = getenv("MLCHECK_CERT_BASE");
  if (base) {
    FILE *probe = fopen(base, "rb");
    if (probe) {
      fclose(probe);
      scan(base);
      printf("certificate: extending %s, %llu declarations done\n", base, (unsigned long long)im_count(&doneDecls));
    }
  }
  out = fopen(path, "w");   /* text mode: CRLF lines, as Poly/ML writes them */
  if (!out) fatal("cannot write the certificate %s", path);
  setvbuf(out, NULL, _IOFBF, 1 << 20);
}
void cert_close(void) {
  if (!out) return;
  fclose(out); out = NULL;
  printf("certificate: %d facts made, %ld written, %ld roots written before, %ld missing, %ld chains found made",
         nFacts, written, reused, missing, transReused);
  if (cert_skipped > 0) printf(", %ld declarations certified before", cert_skipped);
  printf("\n");
}
