/* Certificates (cert.sml): how each declaration was checked, as facts with rules and premises.
   The format is described at the top of ../cert.sml. */
#include "mlc.h"
#include "cfmt.h"

/* a worker's certificate state is its own (cert_workerPhase): its facts numbered from 1, its
   records to its file, merged by the main thread (cert_mergeRange) */
TLS bool cert_on = false;
/* the certificate being written: the main thread's (a module's, kept for its merge after the main
   thread has gone on: cert_detach) or a worker's file. W: the thread's own, or the one a merge
   writes to (cert_mergeInto) */
typedef struct Writer {
  FILE *out; CW cw;
  IMap writtenT, writtenL;
  long tCount, fCount, lOff, tOff, fOff;
  bool rawIds;
  int **wmap; size_t *wcap; int nW;           /* the merge: workers' facts by their numbers */
  long mNext, mStart; int mFrom;
  long lastSkipped, skipped;
  bool shOn; long shLOff, shTOff;            /* what the workers of its proofs start from */
} Writer;
static TLS Writer wself = {.lastSkipped = -1, .skipped = -1};
static TLS Writer *wswap = NULL;
#define W (wswap ? wswap : &wself)
bool g_ctrace = false;   /* MLCHECK_CTRACE=1: facts and links printed as made (debugging) */
/* the records' writer (cfmt.c), on out; MLCHECK_CERT_FORMAT=binary: the binary format */
static bool certBin(void) {
  static int b = -1;
  if (b < 0) { const char *e = getenv("MLCHECK_CERT_FORMAT"); b = e && strcmp(e, "binary") == 0; }
  return b == 1;
}
/* out set to f, a new file: its rule codes from 0 (bin: the format, as the base's when extending) */
/* a certificate being written: a file, or a worker's records in memory */
static bool writing(void) { return W->out || W->cw.mb; }
static void setOut(FILE *f, bool bin) { W->out = f; cw_reset_rules(&W->cw); W->cw.f = f; W->cw.bin = bin; }
static TLS long *lbuf[3]; static TLS int lbcap[3];
static long *lb(int k, int n) {
  if (n > lbcap[k]) { lbcap[k] = n + 64; lbuf[k] = xrealloc(lbuf[k], lbcap[k] * sizeof(long)); }
  return lbuf[k];
}
static void sqstr(Str *b, const char *s) {
  str_addn(b, "\"", 1);
  for (; *s; s++) { if (*s == '"' || *s == '\\') str_addn(b, "\\", 1); str_addn(b, s, 1); }
  str_addn(b, "\"", 1);
}
static void textRec(Str *b) { Rec r; memset(&r, 0, sizeof r); r.k = 'x'; r.s = b->s; r.slen = b->n; cw_rec(&W->cw, &r); }

enum { F_EQ, F_TY };
typedef struct {
  uint8_t kind;
  const char *rule;
  Term *lhs, *rhs;
  int *prem; int nprem;
  Term **aux; int naux;
  int *nums; int nnums;
} Fact;

static TLS Fact *facts = NULL; static TLS Fvs **hyps = NULL;
/* a fact's number in the certificate once written (0: not written). Terms' numbers: writtenT's
   values. The certificate numbers terms and facts in the order written (W->tCount, W->fCount: the last
   ones); a worker's file has the checker's ids instead (W->rawIds: node id + W->tOff, fnum), which the
   merge maps to the certificate's numbers */
static TLS long *writtenF = NULL;
static TLS int nFacts = 0, capFacts = 0;
static TLS IMap eqF, tyF, linkF, reflF, symF, doneDecls, proofT, originM, markM;
/* MLCHECK_CERT_INFER: the typing facts left to the replay (infer, by node: their type not stated) */
static TLS IMap infF;
static TLS long missing = 0, missingShown = 0, written = 0, reused = 0, transReused = 0, dirtyEq = 0;
long cert_skipped = 0;
/* a fact's number: after workers' facts were merged, the main thread's later facts are numbered
   past theirs (brFrom: the facts made before each merge, brCum: the numbers taken by then) */
static TLS int *brFrom = NULL; static TLS long *brCum = NULL; static TLS int nBr = 0, capBr = 0;
static long fnum(int i) {
  long r = i + W->fOff;
  int lo = 0, hi = nBr;   /* the last break with brFrom < i */
  while (lo < hi) { int m = (lo + hi) / 2; if (brFrom[m] < i) lo = m + 1; else hi = m; }
  return lo > 0 ? r + brCum[lo - 1] : r;
}

static const char *R_REFL = "refl", *R_SYM = "sym", *R_TRANS = "trans", *R_MISSING = "missing", *R_INFER = "infer", *R_INFERU = "inferu";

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
  if (g_worker) return false;   /* the main thread queued it to be checked */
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
static TLS IMap varsM, nodeVarM; static TLS bool varsInit = false;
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
  /* an inferred typing: its premises are of subterms, under the term's binders */
  if (f->kind == F_TY && (f->rule == R_INFER || f->rule == R_INFERU)) return fvs_union(cert_vars(f->lhs), cert_vars(f->rhs));
  Fvs *h = NULL;
  for (int k = 0; k < f->nprem; k++) h = fvs_union(hyps[f->prem[k]], h);
  if (f->kind == F_EQ && (strcmp(f->rule, "binder") == 0 || strcmp(f->rule, "eta") == 0)) {
    for (int k = 0; k < f->naux; k++) h = removeVarId(varId(f->aux[k]), h);
  } else if (f->kind == F_TY && (strcmp(f->rule, "lam") == 0 || strcmp(f->rule, "pi") == 0 || strcmp(f->rule, "let") == 0)) {
    Term *l = f->lhs;
    if (l->kind == K_LAM || l->kind == K_PI || l->kind == K_LET) h = removeVarId(varId(l->u.c.a), h);
  }
  return fvs_union(fvs_union(cert_vars(f->lhs), cert_vars(f->rhs)), h);
}

/* the facts' own arrays (premises, auxiliary terms, numbers): in blocks that end with the module
   when the facts do (MLCHECK_CERT_FORGET), else kept. From the stage tree */
typedef struct FBlock { struct FBlock *next; size_t used, size; } FBlock;
static TLS FBlock *fblocks = NULL;
/* the certificate's memory (fact blocks and the fact arrays), counted in the heap limit (tick_check) */
size_t g_cert_bytes = 0;
static void *falloc(size_t n) {
  n = (n + 15) & ~(size_t)15;
  if (!fblocks || fblocks->size - fblocks->used < n) {
    size_t sz = n > (1u << 22) ? n : (1u << 22);
    FBlock *b = xmalloc(sizeof(FBlock) + sz); b->next = fblocks; b->used = 0; b->size = sz; fblocks = b;
    ATOMIC_ADD(g_cert_bytes, sizeof(FBlock) + sz); g_my_bytes += (long)(sizeof(FBlock) + sz);
  }
  void *r = (char *)(fblocks + 1) + fblocks->used; fblocks->used += n; return r;
}
static void ffreeAll(void) { while (fblocks) { FBlock *b = fblocks; fblocks = b->next; ATOMIC_SUB(g_cert_bytes, sizeof(FBlock) + b->size); g_my_bytes -= (long)(sizeof(FBlock) + b->size); free(b); } }
/* MLCHECK_CERT_STATS: the facts made, by rule (printed with the certificate's summary) */
static TLS int statsOn = -1; static TLS const char *statRule[256]; static TLS long statN[256]; static TLS int nStat;
static void statCount(const char *rule) {
  for (int k = 0; k < nStat; k++) if (statRule[k] == rule) { statN[k]++; return; }
  if (nStat < 256) { statRule[nStat] = rule; statN[nStat++] = 1; }
}
static int fnew(int kind, const char *rule, Term *lhs, Term *rhs, const int *prem, int np, Term **aux, int naux, const int *nums, int nnums) {
  nFacts++;
  if (statsOn < 0) statsOn = getenv("MLCHECK_CERT_STATS") ? 1 : 0;
  if (statsOn) statCount(rule);
  if (g_ctrace) {
    printf("NEW %d %s %u %u ", nFacts, rule, lhs->id, rhs->id);
    for (int k = 0; k < np; k++) printf(k ? ",%d" : "%d", prem[k]);
    printf("\n");
  }
  if (nFacts >= capFacts) {
    int nc = capFacts ? 2 * capFacts : 65536;
    facts = xrealloc(facts, nc * sizeof(Fact)); hyps = xrealloc(hyps, nc * sizeof(Fvs *));
    writtenF = xrealloc(writtenF, nc * sizeof(long)); memset(writtenF + capFacts, 0, (nc - capFacts) * sizeof(long));
    ATOMIC_ADD(g_cert_bytes, (size_t)(nc - capFacts) * (sizeof(Fact) + sizeof(Fvs *) + sizeof(long))); g_my_bytes += (long)((size_t)(nc - capFacts) * (sizeof(Fact) + sizeof(Fvs *) + sizeof(long)));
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
  else if (rule != R_INFERU) im_update(&tyF, lhs->id, nFacts);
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

bool cert_find(Term *a, Term *b, int *res) {
  if (a == b) { *res = cert_refl(a); return true; }
  uint64_t v;
  if (im_find(&eqF, key(a, b), &v)) { *res = (int)v; return true; }
  if (im_find(&eqF, key(b, a), &v)) { *res = cert_sym((int)v); return true; }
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
/* a typing the replay infers from t's structure; the premises are the typings of the subterms
   whose own step needs a conversion (or whose subterms do). ty NULL: its type not stated (inferu,
   written with t itself as its type), for the premises of other inferred typings */
int cert_infer(Term *t, Term *ty, const int *prem, int np) {
  uint64_t v;
  if (!ty) {
    if (im_find(&infF, t->id, &v)) return (int)v;
    int i = fnew(F_TY, R_INFERU, t, t, prem, np, NULL, 0, NULL, 0);
    im_insert(&infF, t->id, i);
    return i;
  }
  return fnew(F_TY, R_INFER, t, ty, prem, np, NULL, 0, NULL, 0);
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
bool cert_isZeroProof(Term *t) { return zeroProof(t); }
/* the type a typing fact gives (NULL if the fact is not at hand) */
Term *cert_tyOfFact(int i) { return i > 0 && i <= nFacts && facts[i].kind != F_EQ ? facts[i].rhs : NULL; }
bool cert_tyKnown(Term *t, int *res) {
  uint64_t v; if (im_find(&tyF, t->id, &v)) { *res = (int)v; return true; } return false;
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
static TLS IMap pathM;                     /* node -> index in pathE */
static TLS PathE *pathE = NULL; static TLS int npathE = 0, cappathE = 0;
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
static void pr(const char *s) { if (W->out) fputs(s, W->out); }
static void prnum(long x) { if (x < 0) fprintf(W->out, "~%ld", -x); else fprintf(W->out, "%ld", x); }
/* a name as a quoted string, its quotes and backslashes escaped (the readers unescape) */
static void qstr(const char *s) {
  fputc('"', W->out);
  for (; *s; s++) { if (*s == '"' || *s == '\\') fputc('\\', W->out); fputc(*s, W->out); }
  fputc('"', W->out);
}

static void level(Level *l) {
  if (im_find(&W->writtenL, l->id, NULL)) return;
  switch (l->kind) {
    case L_SUCC: level(l->a); break;
    case L_MAX: case L_IMAX: level(l->a); level(l->b); break;
    default: break;
  }
  im_insert(&W->writtenL, l->id, 1);
  if (!writing()) return;
  Str b; str_init(&b);
  str_addf(&b, "(l %ld ", l->id + W->lOff);
  switch (l->kind) {
    case L_ZERO: str_add(&b, "zero"); break;
    case L_SUCC: str_addf(&b, "succ %ld", l->a->id + W->lOff); break;
    case L_MAX: str_addf(&b, "max %ld %ld", l->a->id + W->lOff, l->b->id + W->lOff); break;
    case L_IMAX: str_addf(&b, "imax %ld %ld", l->a->id + W->lOff, l->b->id + W->lOff); break;
    default: str_add(&b, "param "); sqstr(&b, name_str(l->p));
  }
  str_add(&b, ")");
  textRec(&b); str_free(&b);
}
/* a written term's number */
static long tidS(Term *t) {
  if (W->rawIds) return (long)t->id + W->tOff;
  uint64_t v;
  if (!im_find(&W->writtenT, t->id, &v) || v == 0) fatal("cert: term %u used before it is written", t->id);
  return (long)v;
}
static void term(Term *t) {
  if (im_find(&W->writtenT, t->id, NULL)) return;
  im_insert(&W->writtenT, t->id, 0);   /* its number once written */
  Term *cs[2]; int n = children(t, cs);
  for (int i = 0; i < n; i++) term(cs[i]);
  if (t->kind == K_SORT) level(t->u.l);
  if (t->kind == K_CONST) for (int i = 0; i < t->u.ls->n; i++) level(t->u.ls->l[i]);
  if (!writing()) return;
  /* every written proof marked: its type inferred, if no step of the check needed it */
  bool proofKind = t->kind == K_APP || t->kind == K_LAM || t->kind == K_LET || t->kind == K_PROJ;
  bool zero = proofKind && zeroProof(t);
  if (!W->rawIds) im_update(&W->writtenT, t->id, (uint64_t)++W->tCount);
  Rec r; memset(&r, 0, sizeof r);
  r.k = 't'; r.tk = t->kind; r.id = tidS(t);
  char *lit = NULL;
  switch (t->kind) {
    case K_SORT: r.a = t->u.l->id + W->lOff; break;
    case K_CONST: {
      r.s = name_str(t->x); r.slen = strlen(r.s);
      long *v = lb(0, t->u.ls->n);
      for (int i = 0; i < t->u.ls->n; i++) v[i] = t->u.ls->l[i]->id + W->lOff;
      r.ls = v; r.nls = t->u.ls->n; break;
    }
    case K_VAR: r.x = t->x; r.a = tidS(t->u.c.a); if (t->u.c.b) { r.hasB = true; r.b = tidS(t->u.c.b); } break;
    case K_APP: case K_LAM: case K_PI: case K_LET: r.a = tidS(t->u.c.a); r.b = tidS(t->u.c.b); break;
    case K_LIT: lit = mpz_get_str(NULL, 10, t->u.n); r.s = lit; r.slen = strlen(lit); break;
    case K_PROJ: r.s = name_str(t->u.pj.s); r.slen = strlen(r.s); r.x = t->x; r.a = tidS(t->u.pj.e); break;
  }
  cw_rec(&W->cw, &r);
  if (lit) { void (*fr)(void *, size_t); mp_get_memory_functions(NULL, NULL, &fr); fr(lit, strlen(lit) + 1); }
  if (zero || (proofKind && im_find(&proofT, t->id, NULL))) {
    Rec m; memset(&m, 0, sizeof m); m.k = zero ? 'p' : 'q'; m.id = tidS(t); cw_rec(&W->cw, &m);
  }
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
      /* writing a term may infer its type, making facts: f is fetched again */
      term(f->lhs); f = fact(i); term(f->rhs); f = fact(i);
      for (int k = 0; k < f->naux; k++) { term(f->aux[k]); f = fact(i); }
      writtenF[i] = W->rawIds ? fnum(i) : ++W->fCount; written++;
      if (writing()) {
        Rec r; memset(&r, 0, sizeof r);
        r.k = f->kind == F_EQ ? 'e' : 'y'; r.id = writtenF[i]; r.rule = f->rule; r.lhs = tidS(f->lhs); r.rhs = tidS(f->rhs);
        long *p = lb(0, f->nprem), *a = lb(1, f->naux), *nu = lb(2, f->nnums);
        for (int k = 0; k < f->nprem; k++) p[k] = writtenF[f->prem[k]];
        for (int k = 0; k < f->naux; k++) a[k] = tidS(f->aux[k]);
        for (int k = 0; k < f->nnums; k++) nu[k] = f->nums[k];
        r.ls = p; r.nls = f->nprem; r.aux = a; r.naux = f->naux; r.nums = nu; r.nnums = f->nnums;
        cw_rec(&W->cw, &r);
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
  Str b; str_init(&b);
  str_add(&b, "(d "); sqstr(&b, name); str_addf(&b, " %s (", kind);
  for (int k = 0; k < nlps; k++) { if (k) str_add(&b, " "); sqstr(&b, name_str(lps[k])); }
  str_addf(&b, ") %ld", tidS(ty));
  if (value) str_addf(&b, " %ld", tidS(value));
  str_add(&b, " (");
  for (int k = 0; k < nroots; k++) str_addf(&b, k ? " %ld" : "%ld", writtenF[roots[k]]);
  /* then the statement's place in the environment's order (CDecl.seq): a theorem's statement
     came before its proof (checked by a worker); a definition is certified before it is added,
     and takes the next place */
  CDecl *cd = lookup(name_intern(name));
  str_addf(&b, ") %ld)", cd && cd->seq > 0 ? cd->seq : declSeqNext());
  textRec(&b); str_free(&b);
}

/* a certificate to append to: its declarations, and the numbers past its own */
static long numAt(const char *l, size_t i) {
  long n = 0; bool any = false;
  while (l[i] >= '0' && l[i] <= '9') { n = n * 10 + (l[i] - '0'); i++; any = true; }
  return any ? n : 0;
}
static void bump(long *r, long n) { if (n >= *r) *r = n + 1; }
static void scanLine(const char *line);
static void scan(const char *path) {
  if (cert_is_binary(path)) {
    FILE *bf = fopen(path, "rb");
    if (!bf) return;
    static CR c; cr_init(&c, bf); c.wantRules = true;
    Rec rr;
    while (cr_next(&c, &rr)) {
      if (rr.k == 'r') cw_known_rule(&W->cw, (int)rr.x, rr.rule);
      else if (rr.k == 't') bump(&W->tOff, rr.id);
      else if (rr.k == 'e' || rr.k == 'y') bump(&W->fOff, rr.id);
      else if (rr.k == 'x') scanLine(rr.s);
    }
    fclose(bf);
    return;
  }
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
    scanLine(line);
    if (c == EOF) break;
  }
  free(line); fclose(in);
}
static void scanLine(const char *cline) {
  char *line = (char *)cline;
  {
    if (strncmp(line, "(l ", 3) == 0) bump(&W->lOff, numAt(line, 3));
    else if (strncmp(line, "(t ", 3) == 0) bump(&W->tOff, numAt(line, 3));
    else if (strncmp(line, "(e ", 3) == 0 || strncmp(line, "(y ", 3) == 0) bump(&W->fOff, numAt(line, 3));
    else if (strncmp(line, "(d \"", 4) == 0) {
      /* the name, unescaped in place */
      char *r = line + 4, *w = line + 4;
      while (*r && *r != '"') { if (*r == '\\' && r[1]) r++; *w++ = *r++; }
      im_update(&doneDecls, (uint64_t)name_intern_n(line + 4, (size_t)(w - (line + 4))), 1);
    }
  }
}

/* MLCHECK_CERT_BASE=<certificate> (run.sh sets it with MLCHECK_CERT_REUSE=1): its declarations
   are done and its numbers taken; this run's records go to MLCHECK_CERT, which run.sh then
   appends to the base */
void cert_open(const char *path) {
  im_init(&eqF, 4096); im_init(&tyF, 4096); im_init(&linkF, 4096); im_init(&reflF, 4096); im_init(&infF, 4096);
  im_init(&symF, 4096); im_init(&W->writtenT, 4096); im_init(&W->writtenL, 1024); im_init(&doneDecls, 1024);
  im_init(&pathM, 4096); im_init(&proofT, 4096); im_init(&originM, 4096); im_init(&markM, 4096);
  cert_on = true;
  const char *base = getenv("MLCHECK_CERT_BASE");
  bool bin = certBin();
  setOut(NULL, bin);
  if (base) {
    FILE *probe = fopen(base, "rb");
    if (probe) {
      fclose(probe);
      /* the part appended is in the base's format */
      bin = cert_is_binary(base); W->cw.bin = bin;
      scan(base);
      printf("certificate: extending %s, %llu declarations done\n", base, (unsigned long long)im_count(&doneDecls));
    }
  }
  W->out = fopen(path, bin ? "wb" : "w");   /* text mode: CRLF lines, as Poly/ML writes them */
  if (!W->out) fatal("cannot write the certificate %s", path);
  setvbuf(W->out, NULL, _IOFBF, 1 << 20);
  /* the numbers go on from the base's */
  W->rawIds = false; W->tCount = W->tOff > 0 ? W->tOff - 1 : 0; W->fCount = W->fOff > 0 ? W->fOff - 1 : 0;
  if (bin) cw_init_seq(&W->cw, W->out, W->tCount, W->fCount); else cw_init(&W->cw, W->out, false);
}
/* MLCHECK_CERT_DIR: the next module's certificate. Each certificate stands alone: the terms,
   levels and facts the module's records need are written again, though an earlier module of
   the run wrote them; what the checker knows (facts, caches) stays */
/* MLCHECK_CERT_FORGET=1 (with MLCHECK_CERT_DIR): the facts end with the module too (in a run
   over many modules their table is most of the memory), and with them what the checker knows by
   them (caches, classes of convertible terms). A type known from before gets its typing fact
   again where one is asked for (tc.c: tyOf, tyFact, inheritTy). Ported from the stage tree */
static void forgetFacts(void) {
  extern void tc_forget(void);
  tc_forget();
  if (varsInit) { im_clear(&varsM); im_clear(&nodeVarM); }
  clearTemp();
  im_clear(&eqF); im_clear(&tyF); im_clear(&linkF); im_clear(&reflF); im_clear(&symF); im_clear(&infF);
  extern void tc_inferForget(void); tc_inferForget();
  im_clear(&pathM); npathE = 0;
}
void cert_switch(const char *path) {
  if (!cert_on) { cert_open(path); return; }
  if (W->out) fclose(W->out);
  im_free(&W->writtenT); im_free(&W->writtenL);
  im_init(&W->writtenT, 4096); im_init(&W->writtenL, 1024);
  if (writtenF) memset(writtenF, 0, capFacts * sizeof(long));
  if (getenv("MLCHECK_CERT_FORGET")) {
    forgetFacts(); nFacts = 0; nBr = 0;
    ffreeAll();
    /* the term-keyed marks (mostly of temporaries, never cleared: most of a long run's maps) */
    im_clear(&markM); im_clear(&proofT); im_clear(&originM);
    /* the module's nodes below the permanent tier: nothing refers to them now (MLCHECK_RECLAIM=0:
       kept, as before) */
    { static int rc = -1; if (rc < 0) { const char *e = getenv("MLCHECK_RECLAIM"); rc = !(e && strcmp(e, "0") == 0); }
      if (rc) { size_t n = term_reclaim(true); if (getenv("MLCHECK_MEMDEBUG")) printf("[mem] %zu nodes freed\n", n); } }
    /* the tables of a module with very many facts are not kept at that size */
    if (capFacts > (1 << 20)) { free(facts); free(hyps); free(writtenF); facts = NULL; hyps = NULL; writtenF = NULL; ATOMIC_SUB(g_cert_bytes, (size_t)capFacts * (sizeof(Fact) + sizeof(Fvs *) + sizeof(long))); capFacts = 0; }
  }
  W->out = fopen(path, certBin() ? "wb" : "w");
  if (!W->out) fatal("cannot write the certificate %s", path);
  setvbuf(W->out, NULL, _IOFBF, 1 << 20);
  setOut(W->out, certBin());
  W->rawIds = false; W->tCount = 0; W->fCount = 0;
  if (certBin()) cw_init_seq(&W->cw, W->out, 0, 0); else cw_init(&W->cw, W->out, false);
}
void cert_close(void) {
  if (!W->out) return;
  fclose(W->out); W->out = NULL; W->cw.f = NULL;
  printf("certificate: %d facts made, %ld written, %ld roots written before, %ld missing, %ld chains found made, %ld chains through other variables",
         nFacts, written, reused, missing, transReused, dirtyEq);
  if (cert_skipped > 0) printf(", %ld declarations certified before", cert_skipped);
  printf("\n");
  if (statsOn > 0)
    for (int k = 0; k < nStat; k++) if (statN[k] >= 1000) printf("  facts by rule: %-24s %ld\n", statRule[k], statN[k]);
}

/* ---------------- threads: a worker's certificate, merged by the main thread ---------------- */
/* the main thread's state the workers start from (set by cert_mergeBegin, before they run) */
static TLS bool wInit = false;
void cert_workerPhase(MBuf *o, bool shOn, long shLOff, long shTOff) {
  IMap *ms[] = {&eqF, &tyF, &linkF, &reflF, &symF, &infF, &W->writtenT, &W->writtenL, &pathM, &proofT, &originM, &markM};
  if (!wInit) {
    for (int k = 0; k < 12; k++) im_init(ms[k], 4096);
    im_init(&varsM, 4096); im_init(&nodeVarM, 4096); varsInit = true; wInit = true;
  } else {
    for (int k = 0; k < 12; k++) im_clear(ms[k]);
    im_clear(&varsM); im_clear(&nodeVarM);
  }
  npathE = 0; nFacts = 0; nBr = 0; ffreeAll();
  /* a large fact table not kept */
  if (capFacts > (1 << 20)) { free(facts); free(hyps); free(writtenF); facts = NULL; hyps = NULL; writtenF = NULL; size_t b = (size_t)capFacts * (sizeof(Fact) + sizeof(Fvs *) + sizeof(long)); ATOMIC_SUB(g_cert_bytes, b); g_my_bytes -= (long)b; capFacts = 0; }
  if (writtenF) memset(writtenF, 0, capFacts * sizeof(long));
  cert_on = shOn; W->lOff = shLOff; W->tOff = shTOff; W->fOff = 0;
  W->out = NULL; cw_reset_rules(&W->cw); cw_initMem(&W->cw, o); W->rawIds = true;
  tc_workerReset();
}
/* a worker's job: its records start a part, which the merge reads alone; its rule codes defined
   in it again (the merge reads a worker's jobs in the module's order, not the order written: a
   code defined in a job read later took the name it had before, in an earlier phase) */
void cert_jobStart(void) { if (writing() && W->cw.bin) { cw_reset_rules(&W->cw); cw_part(&W->cw); } }

/* the merge: a worker's fact k is numbered wmap[w][k], given as its record is merged (premises
   come first in a worker's records, and its jobs are merged in order); term and level records
   the certificate has already are left W->out, with a term's p or q mark */
void cert_mergeBegin(bool *shOn, long *shLOff, long *shTOff) {
  *shOn = cert_on; *shLOff = W->lOff; *shTOff = W->tOff;
  W->mFrom = nFacts; W->mStart = W->mNext = fnum(nFacts + 1);
}
static void wset(int w, long k, long g) {
  if (w >= W->nW) {
    int nn = w + 1;
    W->wmap = xrealloc(W->wmap, nn * sizeof *W->wmap); W->wcap = xrealloc(W->wcap, nn * sizeof *W->wcap);
    for (int q = W->nW; q < nn; q++) { W->wmap[q] = NULL; W->wcap[q] = 0; }
    W->nW = nn;
  }
  if ((size_t)k >= W->wcap[w]) {
    size_t c = W->wcap[w] ? W->wcap[w] : 65536; while (c <= (size_t)k) c *= 2;
    W->wmap[w] = xrealloc(W->wmap[w], c * sizeof(int)); W->wcap[w] = c;
  }
  W->wmap[w][k] = (int)g;
}
static long wget(int w, long k) {
  if (w >= W->nW || k < 1 || (size_t)k >= W->wcap[w]) fatal("merge: worker %d fact %ld unknown", w, k);
  return W->wmap[w][k];
}
static long rdnum(const char **p) { long n = 0; while (**p >= '0' && **p <= '9') { n = n * 10 + (**p - '0'); (*p)++; } return n; }
/* the numbers of the list at p (after its '('), mapped; p past its ')' */
static const char *mapList(const char *p, int w) {
  bool first = true;
  while (*p && *p != ')') {
    if (*p == ' ') { p++; continue; }
    long k = rdnum(&p);
    fprintf(W->out, first ? "%ld" : " %ld", wget(w, k)); first = false;
  }
  if (*p == ')') { fputc(')', W->out); p++; }
  return p;
}
static void mergeLine(char *l, int w) {
  if (l[0] == '(' && l[2] == ' ' && (l[1] == 't' || l[1] == 'l')) {
    const char *p = l + 3; long id = rdnum(&p);
    IMap *m = l[1] == 't' ? &W->writtenT : &W->writtenL;
    uint64_t key = (uint64_t)(id - (l[1] == 't' ? W->tOff : W->lOff));
    if (im_find(m, key, NULL)) { if (l[1] == 't') W->lastSkipped = id; return; }
    im_insert(m, key, 1);
    if (l[1] == 't') W->lastSkipped = -1;
  } else if (l[0] == '(' && l[2] == ' ' && (l[1] == 'p' || l[1] == 'q')) {
    const char *p = l + 3; long id = rdnum(&p);
    if (id == W->lastSkipped) return;
  } else if (l[0] == '(' && l[2] == ' ' && (l[1] == 'e' || l[1] == 'y')) {
    const char *p = l + 3; long k = rdnum(&p);
    long g = W->mNext++; wset(w, k, g);
    fprintf(W->out, "(%c %ld", l[1], g);
    const char *q = strchr(p, '(');
    if (!q) fatal("merge: a fact without premises");
    fwrite(p, 1, q - p + 1, W->out);
    p = mapList(q + 1, w);
    fputs(p, W->out); fputc('\n', W->out);
    return;
  } else if (l[0] == '(' && l[1] == 'd' && l[2] == ' ') {
    char *q = strrchr(l, '(');
    if (!q) fatal("merge: a declaration without roots");
    fwrite(l, 1, q - l + 1, W->out);
    const char *p = mapList(q + 1, w);
    fputs(p, W->out); fputc('\n', W->out);
    return;
  }
  fputs(l, W->out); fputc('\n', W->out);
}
/* binary: a worker's records decoded, mapped as above, and written again in the main thread's
   stream (its deltas and rule codes). A reader per worker, its rule codes kept from range to range */
static CR **wcr = NULL; static int nWcr = 0;
/* a worker's term (node id + tOff) by its number in the certificate */
static long mapT(long raw) {
  uint64_t v;
  if (!im_find(&W->writtenT, (uint64_t)(raw - W->tOff), &v) || v == 0) fatal("merge: term %ld not written", raw);
  return (long)v;
}
/* a quoted string at p: p past it */
static const char *skipQ(const char *p) {
  if (*p != '"') fatal("merge: a declaration line: a name expected");
  for (p++; *p && *p != '"'; p++) if (*p == '\\' && p[1]) p++;
  if (*p == '"') p++;
  return p;
}
static void mergeText(const char *l, size_t n, int w) {
  if (n > 3 && l[0] == '(' && l[1] == 'l' && l[2] == ' ') {
    const char *p = l + 3; long id = rdnum(&p);
    uint64_t key = (uint64_t)(id - W->lOff);
    if (im_find(&W->writtenL, key, NULL)) return;
    im_insert(&W->writtenL, key, 1);
  } else if (n > 3 && l[0] == '(' && l[1] == 'd' && l[2] == ' ') {
    /* (d "name" kind ("lp" ...) ty [value] (roots)): the terms and roots mapped */
    const char *p = skipQ(l + 3);
    while (*p == ' ') p++;
    while (*p && *p != ' ') p++;          /* kind */
    while (*p == ' ') p++;
    if (*p != '(') fatal("merge: a declaration line: parameters expected");
    for (p++; *p && *p != ')';) { if (*p == '"') p = skipQ(p); else p++; }
    if (*p == ')') p++;
    Str b; str_init(&b); str_addn(&b, l, (size_t)(p - l));
    while (*p == ' ') p++;
    long ty = rdnum(&p); str_addf(&b, " %ld", mapT(ty));
    while (*p == ' ') p++;
    if (*p >= '0' && *p <= '9') { long v = rdnum(&p); str_addf(&b, " %ld", mapT(v)); while (*p == ' ') p++; }
    if (*p != '(') fatal("merge: a declaration line: roots expected");
    str_add(&b, " (");
    p++; bool first = true;
    while (*p && *p != ')') {
      if (*p == ' ') { p++; continue; }
      long k = rdnum(&p);
      str_addf(&b, first ? "%ld" : " %ld", wget(w, k)); first = false;
    }
    str_add(&b, p);
    textRec(&b); str_free(&b);
    return;
  }
  Rec x; memset(&x, 0, sizeof x); x.k = 'x'; x.s = l; x.slen = n; cw_rec(&W->cw, &x);
}
static void mergeRec(Rec *r, int w) {
  switch (r->k) {
    case 'x': mergeText(r->s, r->slen, w); return;
    case 't': {
      uint64_t key = (uint64_t)(r->id - W->tOff);
      if (im_find(&W->writtenT, key, NULL)) { W->skipped = r->id; return; }
      Rec m = *r;
      switch (r->tk) {
        case K_VAR: m.a = mapT(r->a); if (r->hasB) m.b = mapT(r->b); break;
        case K_APP: case K_LAM: case K_PI: case K_LET: m.a = mapT(r->a); m.b = mapT(r->b); break;
        case K_PROJ: m.a = mapT(r->a); break;
        default: break;
      }
      m.id = ++W->tCount;
      im_insert(&W->writtenT, key, (uint64_t)m.id); W->skipped = -1;
      cw_rec(&W->cw, &m); return;
    }
    case 'p': case 'q': {
      if (r->id == W->skipped) return;
      Rec m = *r; m.id = mapT(r->id); cw_rec(&W->cw, &m); return;
    }
    case 'e': case 'y': {
      long g = ++W->fCount; W->mNext++;
      long *p = lb(0, r->nls), *a = lb(1, r->naux);
      for (int k = 0; k < r->nls; k++) p[k] = wget(w, r->ls[k]);
      for (int k = 0; k < r->naux; k++) a[k] = mapT(r->aux[k]);
      wset(w, r->id, g);
      Rec m = *r; m.id = g; m.ls = p; m.aux = a; m.lhs = mapT(r->lhs); m.rhs = mapT(r->rhs);
      cw_rec(&W->cw, &m); return;
    }
  }
  fatal("merge: a record of kind %c", r->k);
}
void cert_mergeRange(FILE *in, long long off0, long long off1, int w) {
  if (!W->out || off1 <= off0) return;
  if (fseeko64(in, off0, SEEK_SET) != 0) fatal("merge: cannot seek");
  /* a worker's file is binary (its ids the checker's), whatever the certificate's format */
  {
    if (w >= nWcr) { wcr = xrealloc(wcr, (w + 1) * sizeof *wcr); for (int q = nWcr; q <= w; q++) wcr[q] = NULL; nWcr = w + 1; }
    if (!wcr[w]) { wcr[w] = xcalloc(1, sizeof(CR)); cr_init(wcr[w], NULL); }
    CR *c = wcr[w];
    cr_seek(c, in, (uint64_t)off0);
    Rec rr;
    while (cr_offset(c) < (uint64_t)off1 && cr_next(c, &rr)) mergeRec(&rr, w);
    return;
  }
  long long left = off1 - off0;
  size_t cap = 1 << 22, have = 0; char *buf = xmalloc(cap + 1);
  for (;;) {
    size_t want = cap - have; if ((long long)want > left) want = (size_t)left;
    size_t got = want ? fread(buf + have, 1, want, in) : 0;
    left -= got; have += got;
    size_t start = 0;
    for (size_t i = 0; i < have; i++)
      if (buf[i] == '\n') { buf[i] = 0; if (i > start && buf[i - 1] == '\r') buf[i - 1] = 0; mergeLine(buf + start, w); start = i + 1; }
    if (got == 0) { if (start < have) { buf[have] = 0; mergeLine(buf + start, w); } break; }
    if (start == 0 && have == cap) { cap *= 2; buf = xrealloc(buf, cap + 1); continue; }
    memmove(buf, buf + start, have - start); have -= start;
  }
  free(buf);
}
void cert_mergeEnd(void) {
  long taken = W->mNext - W->mStart;
  if (taken <= 0 || wswap) return;   /* a detached certificate: its module's facts are gone */
  if (nBr == capBr) { capBr = capBr ? 2 * capBr : 16; brFrom = xrealloc(brFrom, capBr * sizeof(int)); brCum = xrealloc(brCum, capBr * sizeof(long)); }
  brFrom[nBr] = W->mFrom; brCum[nBr] = (nBr ? brCum[nBr - 1] : 0) + taken; nBr++;
}

/* MLCHECK_OVERLAP: the module's certificate kept for the merge of its proofs, which comes after
   the main thread has gone on to the next modules; the main thread starts a new one (cert_switch) */
CertW *cert_detach(void) {
  if (!wself.out) return NULL;
  Writer *d = xmalloc(sizeof *d); *d = wself;
  memset(&wself, 0, sizeof wself); wself.lastSkipped = wself.skipped = -1;
  im_init(&wself.writtenT, 4096); im_init(&wself.writtenL, 1024);
  return d;
}
/* the merge's writer: a detached certificate, or (NULL) the thread's own */
void cert_mergeInto(CertW *w) { wswap = w; }
/* a detached certificate complete: closed and freed */
void cert_finishDetached(CertW *w) {
  if (!w) return;
  if (w->out) fclose(w->out);
  im_free(&w->writtenT); im_free(&w->writtenL);
  for (int q = 0; q < w->nW; q++) free(w->wmap[q]);
  free(w->wmap); free(w->wcap); free(w);
}

/* a worker's records in memory, from off0 to off1 */
void cert_mergeRangeMem(const MBuf *m, long long off0, long long off1, int w) {
  if (!W->out || off1 <= off0) return;
  if (w >= nWcr) { wcr = xrealloc(wcr, (w + 1) * sizeof *wcr); for (int q = nWcr; q <= w; q++) wcr[q] = NULL; nWcr = w + 1; }
  if (!wcr[w]) { wcr[w] = xcalloc(1, sizeof(CR)); cr_init(wcr[w], NULL); }
  CR *c = wcr[w];
  cr_seekMem(c, m, (uint64_t)off0);
  Rec rr;
  while (cr_offset(c) < (uint64_t)off1 && cr_next(c, &rr)) mergeRec(&rr, w);
}
