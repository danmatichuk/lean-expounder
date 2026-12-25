/* Certificates (cert.sml): how each declaration was checked, as facts with rules and premises.
   The format is described at the top of ../cert.sml. */
#include "mlc.h"

bool cert_on = false;
bool g_ctrace = false;   /* MLCHECK_CTRACE=1: facts and links printed as made (debugging) */
static FILE *out = NULL;

enum { F_EQ, F_TY, F_SUB };   /* F_SUB: lhs is a subset of rhs (relevelling: sorts are cumulative); written as a typing */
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
static IMap eqF, tyF, linkF, reflF, symF, writtenT, writtenL, doneDecls, proofT, originM, markM;
static long missing = 0, missingShown = 0, written = 0, reused = 0, transReused = 0, dirtyEq = 0;
long cert_skipped = 0;
static long lOff = 0, tOff = 0, fOff = 0;
/* the facts forgotten within the module (cert_unitEnd): their numbers are not given again, the
   table starts over; a fact's number in the file is its index + fOff + fEpoch */
static long fEpoch = 0;

static const char *R_REFL = "refl", *R_SYM = "sym", *R_TRANS = "trans", *R_MISSING = "missing";

void iv_push(IVec *v, int x) {
  if (v->n == v->cap) {
    int nc = v->cap ? 2 * v->cap : 8; int *nv = salloc(nc * sizeof(int));
    if (v->n) memcpy(nv, v->v, v->n * sizeof(int));
    v->v = nv; v->cap = nc;
  }
  v->v[v->n++] = x;
}

bool g_trustModule = false;   /* a "trusted" module of the list: all its declarations done */
/* MLCHECK_ONLY=<name>: that declaration checked, every other one added unchecked (a cone test
   without the cone: the modules as they are, one declaration's check timed and profiled) */
static const char *onlyDecl = NULL; static bool onlyRead = false;
bool cert_isDone(const char *name) {
  if (!onlyRead) { onlyDecl = getenv("MLCHECK_ONLY"); onlyRead = true; }
  if (onlyDecl) return strcmp(name, onlyDecl) != 0;
  /* a trusted module's declarations are added unchecked, with a certificate or without */
  return g_trustModule || (cert_on && im_find(&doneDecls, (uint64_t)name_intern(name), NULL));
}
static inline uint64_t key(Term *a, Term *b) { return pair_key(a->id, b->id); }
static inline Fact *fact(int i) { return &facts[i]; }

/* a term's free variables as the certificate has them: variable nodes, an id with a type (the
   export numbers binders locally, so one id has variables of different types, which fvs, by id,
   does not tell apart); the variables of a variable's type with it. Node ids are never reused:
   the sets are kept by them */
static IMap varsM, nodeVarM; static bool varsInit = false;
static Fvs *removeVarId(int32_t i, Fvs *a) {
  int n = fvs_len(a), k = 0; uint64_t v;
  if (n == 0) return a;
  int32_t *buf = malloc(n * sizeof(int32_t));
  for (int j = 0; j < n; j++)
    if (!(im_find(&nodeVarM, (uint32_t)a->v[j], &v) && (int32_t)(uint32_t)v == i)) buf[k++] = a->v[j];
  Fvs *r = k == n ? a : fvs_from(buf, k);
  free(buf);
  return r;
}
static Fvs *vars0(Term *t) {
  if (!t || !t->fvs) return NULL;
  uint64_t v;
  if (im_find(&varsM, t->id, &v)) return (Fvs *)(uintptr_t)v;
  Fvs *r;
  switch (t->kind) {
    case K_VAR:
      im_update(&nodeVarM, t->id, (uint32_t)t->x);
      r = fvs_union(fvs_single((int32_t)t->id), fvs_union(vars0(t->u.c.a), vars0(t->u.c.b)));
      break;
    case K_APP: r = fvs_union(vars0(t->u.c.a), vars0(t->u.c.b)); break;
    case K_LAM: case K_PI: case K_LET: {
      Term *x = t->u.c.a;
      r = fvs_union(fvs_union(vars0(x->u.c.a), vars0(x->u.c.b)), removeVarId(x->x, vars0(t->u.c.b)));
      break;
    }
    case K_PROJ: r = vars0(t->u.pj.e); break;
    default: r = NULL;
  }
  im_insert(&varsM, t->id, (uint64_t)(uintptr_t)r);
  return r;
}
Fvs *cert_vars(Term *t) {
  if (!varsInit) { im_init(&varsM, 4096); im_init(&nodeVarM, 4096); varsInit = true; }
  bool was = g_fvs_scratch; g_fvs_scratch = false;
  Fvs *r = vars0(t);
  g_fvs_scratch = was;
  return r;
}

/* the variables the rule of a fact binds */
static Fvs *hypsOf(const Fact *f) {
  Fvs *h = NULL;
  for (int k = 0; k < f->nprem; k++) h = fvs_union(hyps[f->prem[k]], h);
  if (f->kind == F_EQ && (strcmp(f->rule, "binder") == 0 || strcmp(f->rule, "eta") == 0)) {
    for (int k = 0; k < f->naux; k++) h = removeVarId(varId(f->aux[k]), h);
  } else if (f->kind == F_SUB && strcmp(f->rule, "subPi") == 0) {
    for (int k = 0; k < f->naux; k++) h = removeVarId(varId(f->aux[k]), h);
  } else if (f->kind == F_TY && (strcmp(f->rule, "lam") == 0 || strcmp(f->rule, "pi") == 0 || strcmp(f->rule, "let") == 0)) {
    Term *l = f->lhs;
    if (l->kind == K_LAM || l->kind == K_PI || l->kind == K_LET) h = removeVarId(varId(l->u.c.a), h);
  }
  return fvs_union(fvs_union(cert_vars(f->lhs), cert_vars(f->rhs)), h);
}

/* MLCHECK_CERT_UNIT_FACTS=<n> (0: no limit): a unit of declarations (relevelling) that makes
   more facts than this fails, in place of filling the memory; the unit starts at cert_unit */
/* the facts' own arrays (premises, auxiliary terms, numbers): in blocks that end with the module
   when the facts do (MLCHECK_CERT_FORGET), else kept */
typedef struct FBlock { struct FBlock *next; size_t used, size; } FBlock;
static FBlock *fblocks = NULL;
static void *falloc(size_t n) {
  n = (n + 15) & ~(size_t)15;
  if (!fblocks || fblocks->size - fblocks->used < n) {
    size_t sz = n > (1u << 22) ? n : (1u << 22);
    FBlock *b = xmalloc(sizeof(FBlock) + sz); b->next = fblocks; b->used = 0; b->size = sz; fblocks = b;
  }
  void *r = (char *)(fblocks + 1) + fblocks->used; fblocks->used += n; return r;
}
static void ffreeAll(void) { while (fblocks) { FBlock *b = fblocks; fblocks = b->next; free(b); } }
static long unitFacts = -1; static int unitStart = 0;
void cert_unit(void) { unitStart = nFacts; }
static int fnew(int kind, const char *rule, Term *lhs, Term *rhs, const int *prem, int np, Term **aux, int naux, const int *nums, int nnums) {
  if (unitFacts < 0) { const char *e = getenv("MLCHECK_CERT_UNIT_FACTS"); unitFacts = e ? atol(e) : 0; }
  if (unitFacts > 0 && nFacts - unitStart > unitFacts) { unitStart = nFacts; err("certificate: more facts than MLCHECK_CERT_UNIT_FACTS in one unit"); }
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
  f->nprem = np; f->prem = np ? falloc(np * sizeof(int)) : NULL; if (np) memcpy(f->prem, prem, np * sizeof(int));
  f->naux = naux; f->aux = naux ? falloc(naux * sizeof(Term *)) : NULL; if (naux) memcpy(f->aux, aux, naux * sizeof(Term *));
  f->nnums = nnums; f->nums = nnums ? falloc(nnums * sizeof(int)) : NULL; if (nnums) memcpy(f->nums, nums, nnums * sizeof(int));
  bool dirty;
  {
    size_t m = smark(); bool was = g_fvs_scratch; g_fvs_scratch = true;
    Fvs *h = hypsOf(f);
    /* a chain through terms with variables its ends do not have (union-find links): kept for
       the links, never looked up for its ends, whose context may not have those variables */
    dirty = kind == F_EQ && !fvs_subset(h, fvs_union(cert_vars(lhs), cert_vars(rhs)));
    g_fvs_scratch = was;
    bool shared = h == NULL || h == cert_vars(lhs) || h == cert_vars(rhs);
    for (int k = 0; k < np && !shared; k++) shared = h == hyps[prem[k]];
    hyps[nFacts] = shared ? h : fvs_copy(h);
    srelease(m);
  }
  if (kind == F_EQ) { if (!dirty) im_update(&eqF, key(lhs, rhs), nFacts); else dirtyEq++; }
  else if (kind == F_TY) im_update(&tyF, lhs->id, nFacts);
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
bool cert_isSub(int i) { return fact(i)->kind == F_SUB; }
/* the subset fact made for (a, b) by the rule "sub" is found again (subFact made the same
   facts over and over: a third of the facts of a unit of Init.Grind.Ring.CommSolver) */
static IMap subF; static bool subInit = false;
bool cert_findSub(Term *a, Term *b, int *out) {
  uint64_t v;
  if (subInit && im_find(&subF, key(a, b), &v)) { *out = (int)v; return true; }
  return false;
}
int cert_sub(const char *rule, Term *a, Term *b, const int *prem, int np, Term **aux, int naux) {
  int i = fnew(F_SUB, rule, a, b, prem, np, aux, naux, NULL, 0);
  if (strcmp(rule, "sub") == 0) { if (!subInit) { im_init(&subF, 4096); subInit = true; } im_update(&subF, key(a, b), i); }
  return i;
}
void cert_typing(const char *rule, Term *t, Term *ty, const int *prem, int np) {
  fnew(F_TY, rule, t, ty, prem, np, NULL, 0, NULL, 0);
}
void cert_markProof(Term *t) { im_update(&proofT, t->id, 1); }
/* a node made by instantiating level parameters, and the node it came from (the first) */
void cert_levelOrigin(Term *inst, Term *generic) {
  if (!im_find(&originM, inst->id, NULL)) im_insert(&originM, inst->id, (uint64_t)(uintptr_t)generic);
}
bool cert_hasOrigin(Term *t) { return im_find(&originM, t->id, NULL); }
/* whether a proof is read as 0 (the certificate's p): a proof whose level instance's origin is
   not one would make the origin's translation (a definition c_T, c_V with the levels as
   parameters) differ from the instance's; such a proof is written q, not read as 0 */
static bool zeroProof(Term *t) {
  uint64_t v;
  if (im_find(&markM, t->id, &v)) return v == 1;
  bool r;
  /* a projection is not read as 0: a field's type names the fields before it by their
     projections (the structure's definition), a proof field's too; it is small */
  if (!(t->kind == K_APP || t->kind == K_LAM || t->kind == K_LET)) r = false;
  else {
    cert_typeOf(t);
    /* a proof without a typing fact (its type cached before the certificate) is one too: the
       declarations' terms have such nodes, which the facts' typings read as 0. One with a
       typing fact is one only as that fact was made (a proof's carries its type's sort) */
    r = im_find(&proofT, t->id, NULL) || (!im_find(&tyF, t->id, NULL) && isProof(t));
    /* provisional, for origins that lead back to t (levels instantiated back and forth) */
    im_update(&markM, t->id, r ? 1 : 2);
    if (r && im_find(&originM, t->id, &v)) r = zeroProof((Term *)(uintptr_t)v);
  }
  im_update(&markM, t->id, r ? 1 : 2);
  return r;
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
  bool sub = fvs_subset(h, fvs_union(cert_vars(t), cert_vars(s)));
  g_fvs_scratch = was; srelease(m);
  if (!sub) return false;
  int l[2]; l[0] = path(t, parentOf); l[1] = cert_sym(path(s, parentOf));
  cert_trans(l, 2);
  return true;
}

/* ---------------- output ---------------- */
static void pr(const char *s) { if (out) fputs(s, out); }
static void prnum(long x) { if (x < 0) fprintf(out, "~%ld", -x); else fprintf(out, "%ld", x); }
/* relevelling: a dual level is written as its height, with the unit's solution applied (the
   certificate of a unit is written when its heights are solved, see certFlush in loader.c) */
static inline Level *lvS(Level *l) { return l->kind == L_DUAL ? lv_simp(rl_solved(l)) : l; }
/* a name as a quoted string, its quotes and backslashes escaped (the readers unescape) */
static void qstr(const char *s) {
  fputc('"', out);
  for (; *s; s++) { if (*s == '"' || *s == '\\') fputc('\\', out); fputc(*s, out); }
  fputc('"', out);
}

static void level(Level *l) {
  l = lvS(l);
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
    default: fprintf(out, "param "); qstr(name_str(l->p));
  }
  pr(")\n");
}
/* relevelling: terms that differ only in height unknowns are one term once the heights are
   solved, and facts about them one fact (Init.Grind.AC: 2.1M terms written, 240k different;
   1.5M of 1.8M facts repeated). What is written is keyed by its content: a term by its kind,
   names, solved levels and its parts' written ids; a fact by its kind and its sides' written
   ids. A repeated one is not written, its id stands for the first.
   MLCHECK_CERT_NODEDUP=1: off */
typedef struct { uint64_t h; long *k; int n; long v; } KEnt;
typedef struct { KEnt *e; size_t cap, used; } KTab;
static KTab termK, factK; static IMap canonT; static int *canonF = NULL; static int capCanonF = 0;
static int dedupOn = -1; static long dupTerms = 0, dupFacts = 0;
static bool dedup(void) { if (dedupOn < 0) dedupOn = rl_on && !getenv("MLCHECK_CERT_NODEDUP"); return dedupOn; }
static uint64_t khash(const long *k, int n) {
  uint64_t h = 1469598103934665603ull;
  for (int i = 0; i < n; i++) { h ^= (uint64_t)k[i]; h *= 1099511628211ull; h ^= h >> 29; }
  return h ? h : 1;
}
static KEnt *kslot(KTab *t, uint64_t h, const long *k, int n) {
  for (size_t i = h & (t->cap - 1);; i = (i + 1) & (t->cap - 1)) {
    KEnt *e = &t->e[i];
    if (!e->h) return e;
    if (e->h == h && e->n == n && memcmp(e->k, k, n * sizeof(long)) == 0) return e;
  }
}
/* the value stored for the key, or v stored for it now (found: which) */
static long kget(KTab *t, const long *k, int n, long v, bool *found) {
  if (!t->cap) { t->cap = 1 << 16; t->e = xmalloc(t->cap * sizeof(KEnt)); memset(t->e, 0, t->cap * sizeof(KEnt)); }
  if (2 * (t->used + 1) > t->cap) {
    KTab o = *t; t->cap = 2 * o.cap; t->e = xmalloc(t->cap * sizeof(KEnt)); memset(t->e, 0, t->cap * sizeof(KEnt));
    for (size_t i = 0; i < o.cap; i++) if (o.e[i].h) *kslot(t, o.e[i].h, o.e[i].k, o.e[i].n) = o.e[i];
    free(o.e);
  }
  uint64_t h = khash(k, n); KEnt *e = kslot(t, h, k, n);
  if (e->h) { *found = true; return e->v; }
  e->h = h; e->n = n; e->k = xmalloc(n * sizeof(long)); memcpy(e->k, k, n * sizeof(long)); e->v = v; t->used++;
  *found = false; return v;
}
static bool kfind(KTab *t, const long *k, int n, long *v) {
  if (!t->cap) return false;
  KEnt *e = kslot(t, khash(k, n), k, n);
  if (!e->h) return false;
  *v = e->v; return true;
}
static void kclear(KTab *t) {
  for (size_t i = 0; i < t->cap; i++) if (t->e[i].h) free(t->e[i].k);
  free(t->e); t->e = NULL; t->cap = t->used = 0;
}
static inline long tidS(Term *t) {
  uint64_t c;
  if (dedupOn > 0 && im_find(&canonT, t->id, &c)) return (long)c;
  return (long)t->id + tOff;
}
/* is t a repetition of a written term? (its parts and levels are written) */
static bool termDup(Term *t) {
  if (!dedup() || t->kind == K_LIT) return false;
  static bool init = false; if (!init) { im_init(&canonT, 4096); init = true; }
  long buf[8], *k = buf; int n = 0;
  int nl = t->kind == K_CONST ? t->u.ls->n : 0;
  if (nl + 6 > 8) k = xmalloc((nl + 6) * sizeof(long));
  k[n++] = t->kind;
  switch (t->kind) {
    case K_SORT: k[n++] = lvS(t->u.l)->id; break;
    case K_CONST: k[n++] = t->x; for (int i = 0; i < nl; i++) k[n++] = lvS(t->u.ls->l[i])->id; break;
    case K_VAR: k[n++] = t->x; k[n++] = tidS(t->u.c.a); if (t->u.c.b) k[n++] = tidS(t->u.c.b); break;
    case K_PROJ: k[n++] = t->u.pj.s; k[n++] = t->x; k[n++] = tidS(t->u.pj.e); break;
    default: k[n++] = tidS(t->u.c.a); k[n++] = tidS(t->u.c.b); break;
  }
  bool found; long own = (long)t->id + tOff;
  long v = kget(&termK, k, n, own, &found);
  if (k != buf) free(k);
  if (found && v != own) { im_update(&canonT, t->id, (uint64_t)v); dupTerms++; return true; }
  return false;
}
static void term(Term *t) {
  if (im_find(&writtenT, t->id, NULL)) return;
  im_insert(&writtenT, t->id, 1);
  Term *cs[2]; int n = children(t, cs);
  for (int i = 0; i < n; i++) term(cs[i]);
  if (t->kind == K_SORT) level(t->u.l);
  if (t->kind == K_CONST) for (int i = 0; i < t->u.ls->n; i++) level(t->u.ls->l[i]);
  if (!out) return;
  if (termDup(t)) return;
  /* every written proof marked: its type inferred, if no step of the check needed it */
  bool proofKind = t->kind == K_APP || t->kind == K_LAM || t->kind == K_LET || t->kind == K_PROJ;
  bool zero = proofKind && zeroProof(t);
  fprintf(out, "(t %ld ", tidS(t));
  switch (t->kind) {
    case K_SORT: fprintf(out, "sort %ld", lvS(t->u.l)->id + lOff); break;
    case K_CONST:
      fprintf(out, "const "); qstr(name_str(t->x)); fprintf(out, " (");
      for (int i = 0; i < t->u.ls->n; i++) fprintf(out, i ? " %ld" : "%ld", lvS(t->u.ls->l[i])->id + lOff);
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
    case K_PROJ: fprintf(out, "proj "); qstr(name_str(t->u.pj.s)); fprintf(out, " %d %ld", t->x, tidS(t->u.pj.e)); break;
  }
  pr(")\n");
  if (zero) fprintf(out, "(p %ld)\n", tidS(t));
  else if (proofKind && im_find(&proofT, t->id, NULL)) fprintf(out, "(q %ld)\n", tidS(t));
}

static void term(Term *t);
/* fact i's key if it holds by its sides alone (no variable of a premise beyond theirs) and is
   proved; its sides are written */
static bool factKey(int i, long k[3]) {
  Fact *f = fact(i);
  if (f->rule == R_MISSING) return false;
  term(f->lhs); f = fact(i); term(f->rhs); f = fact(i);
  size_t m = smark(); bool was = g_fvs_scratch; g_fvs_scratch = true;
  bool clean = fvs_subset(hyps[i], fvs_union(cert_vars(f->lhs), cert_vars(f->rhs)));
  g_fvs_scratch = was; srelease(m);
  f = fact(i);
  k[0] = f->kind; k[1] = tidS(f->lhs); k[2] = tidS(f->rhs);
  return clean;
}
static void canonCap(void) {
  if (capCanonF < capFacts) { canonF = xrealloc(canonF, capFacts * sizeof(int)); memset(canonF + capCanonF, 0, (capFacts - capCanonF) * sizeof(int)); capCanonF = capFacts; }
}
/* canonF: 0 for none; an index c as c + 1 if c >= 0, a fact of before the last forget (c < 0) as c */
static inline int canonEnc(long c) { return (int)(c >= 0 ? c + 1 : c); }
static inline long fidS(int i) { int x = dedupOn > 0 && i < capCanonF ? canonF[i] : 0; return x > 0 ? x - 1 : x < 0 ? x : i; }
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
      /* writing a term may infer its type, making facts: f is fetched again */
      term(f->lhs); f = fact(i); term(f->rhs); f = fact(i);
      for (int k = 0; k < f->naux; k++) { term(f->aux[k]); f = fact(i); }
      writtenF[i] = 1;
      if (out && dedup()) {
        long k[3]; canonCap(); canonF[i] = canonEnc(i);
        if (factKey(i, k)) {
          bool found; long v = kget(&factK, k, 3, i + fEpoch, &found);
          if (found && v != i + fEpoch) { canonF[i] = canonEnc(v - fEpoch); dupFacts++; continue; }
        }
        f = fact(i);
      }
      written++;
      if (out) {
        fprintf(out, "(%s %ld %s %ld %ld (", f->kind == F_EQ ? "e" : "y", i + fOff + fEpoch, f->rule, tidS(f->lhs), tidS(f->rhs));
        for (int k = 0; k < f->nprem; k++) fprintf(out, k ? " %ld" : "%ld", fidS(f->prem[k]) + fOff + fEpoch);
        pr(") (");
        for (int k = 0; k < f->naux; k++) fprintf(out, k ? " %ld" : "%ld", tidS(f->aux[k]));
        pr(") (");
        for (int k = 0; k < f->nnums; k++) fprintf(out, k ? " %d" : "%d", f->nums[k]);
        pr("))\n");
      }
    } else {
      /* a repetition of a written fact: neither it nor its premises are written */
      if (out && dedup()) {
        long k[3], v;
        if (factKey(i, k) && kfind(&factK, k, 3, &v) && v != i + fEpoch) { canonCap(); canonF[i] = canonEnc(v - fEpoch); writtenF[i] = 1; dupFacts++; continue; }
        f = fact(i);
      }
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
  fprintf(out, "(d "); qstr(name); fprintf(out, " %s (", kind);
  for (int k = 0; k < nlps; k++) { if (k) fputc(' ', out); qstr(name_str(lps[k])); }
  fprintf(out, ") %ld", tidS(ty));
  if (value) fprintf(out, " %ld", tidS(value));
  pr(" (");
  for (int k = 0; k < nroots; k++) fprintf(out, k ? " %ld" : "%ld", fidS(roots[k]) + fOff + fEpoch);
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
      /* the name, unescaped in place */
      char *r = line + 4, *w = line + 4;
      while (*r && *r != '"') { if (*r == '\\' && r[1]) r++; *w++ = *r++; }
      im_update(&doneDecls, (uint64_t)name_intern_n(line + 4, (size_t)(w - (line + 4))), 1);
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
  im_init(&pathM, 4096); im_init(&proofT, 4096); im_init(&originM, 4096); im_init(&markM, 4096);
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
/* MLCHECK_CERT_DIR: the next module's certificate. Each certificate stands alone: the terms,
   levels and facts the module's records need are written again, though an earlier module of
   the run wrote them; what the checker knows (facts, caches) stays */
static int forgotAt = 0;
static void forgetFacts(void) {
  extern void tc_forget(void);
  tc_forget();
  if (varsInit) { im_clear(&varsM); im_clear(&nodeVarM); }
  clearTemp();
  im_clear(&eqF); im_clear(&tyF); im_clear(&linkF); im_clear(&reflF); im_clear(&symF);
  im_clear(&pathM); npathE = 0;
  if (subInit) im_clear(&subF);
}
/* MLCHECK_CERT_FORGET_FACTS=<n> (with MLCHECK_CERT_FORGET; 0, the default: only at module
   boundaries): between two units of a module, once n facts were made since the last time, the
   facts are forgotten as at a module boundary. The file and the numbering go on: what is
   written stays valid, later records get their facts again */
/* bad: the unit's heights have no solution. Its facts hold only under its constraints, so none
   of them may serve a later unit: forgotten, with what the checker cached by them */
/* after forgetFacts between two units: nothing refers to a fact by its index any more (the maps
   are empty, the unit's declarations are written), so the table and the facts' arrays start over;
   only with MLCHECK_CERT_FORGET (MLCHECK_CERT_REBASE=0: not) */
static void rebase(void) {
  static int on = -1;
  if (on < 0) { const char *e = getenv("MLCHECK_CERT_REBASE"); on = getenv("MLCHECK_CERT_FORGET") && !(e && e[0] == '0') ? 1 : 0; }
  if (!on || nFacts == 0) return;
  fEpoch += nFacts; nFacts = 0; unitStart = 0; forgotAt = 0;
  ffreeAll();
  if (writtenF) memset(writtenF, 0, capFacts);
  if (canonF) memset(canonF, 0, capCanonF * sizeof(int));
}
void cert_unitEnd(bool bad) {
  static long lim = -1;
  if (cert_on && bad) { forgetFacts(); forgotAt = nFacts; rebase(); return; }
  if (lim < 0) { const char *e = getenv("MLCHECK_CERT_FORGET_FACTS"); lim = e && getenv("MLCHECK_CERT_FORGET") ? atol(e) : 0; }
  if (!cert_on || lim <= 0 || nFacts - forgotAt <= lim) return;
  forgetFacts(); forgotAt = nFacts; rebase();
}
void cert_switch(const char *path) {
  if (!cert_on) { cert_open(path); return; }
  if (out) fclose(out);
  im_free(&writtenT); im_free(&writtenL);
  im_init(&writtenT, 4096); im_init(&writtenL, 1024);
  if (writtenF) memset(writtenF, 0, capFacts);
  if (dedupOn > 0) { kclear(&termK); kclear(&factK); im_clear(&canonT); if (canonF) memset(canonF, 0, capCanonF * sizeof(int)); }
  /* MLCHECK_CERT_FORGET=1: the facts end with the module too (their table was most of the memory
     of a run over many modules: 6 of 8 GB after 200 modules of Init), and with them what the
     checker knows by them (caches, classes of convertible terms). A type known from before
     gets its typing fact again where one is asked for (tyFact) */
  if (getenv("MLCHECK_CERT_FORGET")) {
    /* and the temporary terms, which nothing refers to now (kept within a module: the facts
       hold their variable sets, MLCHECK_FREE_DROPPED=0) */
    /* (run with MLCHECK_RL_NORECYCLE=1 and without MLCHECK_FREE_DROPPED=0: the temporary terms
       and their variable sets are then in the generation freed here, and nowhere before) */
    forgetFacts();
    nFacts = 0; unitStart = 0; forgotAt = 0; fEpoch = 0;
    ffreeAll();
    /* what was noted of terms by their numbers: mostly of temporary terms, which are gone; a
       proof is known again by its type (zeroProof) or marked again with its typing fact */
    im_clear(&markM); im_clear(&proofT); im_clear(&originM);
    /* the tables of a module with very many facts are not kept at that size */
    if (capFacts > (1 << 20)) { free(facts); free(hyps); free(writtenF); facts = NULL; hyps = NULL; writtenF = NULL; capFacts = 0; }
    if (capCanonF > (1 << 20)) { free(canonF); canonF = NULL; capCanonF = 0; }
  }
  out = fopen(path, "w");
  if (!out) fatal("cannot write the certificate %s", path);
  setvbuf(out, NULL, _IOFBF, 1 << 20);
}
void cert_close(void) {
  if (!out) return;
  fclose(out); out = NULL;
  printf("certificate: %d facts made, %ld written, %ld roots written before, %ld missing, %ld chains found made, %ld chains through other variables",
         nFacts, written, reused, missing, transReused, dirtyEq);
  if (dedupOn > 0) printf(", %ld terms and %ld facts not written as repetitions", dupTerms, dupFacts);
  if (cert_skipped > 0) printf(", %ld declarations certified before", cert_skipped);
  printf("\n");
}
