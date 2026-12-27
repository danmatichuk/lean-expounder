/* Derivations (cert.sml): how each declaration was checked, as facts with rules and premises.
   The format is described in ../docs/format.md. */
#include "expounder.h"
#include "format.h"
#include <windows.h>

/* a worker's derivation state is its own (derivation_workerPhase): its facts numbered from 1, its
   records to its file, merged by the main thread (derivation_mergeRange) */
TLS bool derivation_on = false;
/* the derivation being written: the main thread's (a module's, kept for its merge after the main
   thread has gone on: derivation_detach) or a worker's file. W: the thread's own, or the one a merge
   writes to (derivation_mergeInto) */
typedef struct Writer {
  FILE *out; CW cw;
  IMap writtenT, writtenL;
  long tCount, fCount, lOff, tOff, fOff;
  bool rawIds;
  int **wmap; size_t *wcap; int nW;           /* the merge: workers' facts by their numbers */
  long mNext, mStart; int mFrom;
  long lastSkipped, skipped;
  bool shOn; long shLOff, shTOff;            /* what the workers of its proofs start from */
  /* the derivation's terms and facts by their records (children and premises as its numbers):
     a record equal to one written is not written again, its number taken (a worker's nodes and
     facts are its own, so two proofs' equal terms came with two ids) */
  KMap structT, structF; bool structInit;
  /* what the derivation leaves out (PREM_*): the first own typing written of each term, and those
     facts by number */
  IMap ownT, ownF; bool ownInit;
  long leftRefl, leftInfer;
  long dedupT, dedupF;
  /* the merge: the last term record taken (a mark may follow it) */
  Rec pend; bool pendOn, pendDedup; long pendRaw, pendNum; uint64_t pk1, pk2;
  char *pendS; size_t pendScap; long *pendLs; int pendLcap;
  /* EXPOUND_SCOPED: a proof's records as a block that nothing after it refers to. While its job
     is merged (scope), what the merge enters goes to these maps, looked at before the writer's
     own, and they are emptied at the block's end: a later record that needs one of its terms or
     facts gets it written again. The blocks: bytes off0..off1, terms t0+1..t1, facts f0+1..f1 */
  bool scope, scRec, scInit; IMap scT, scL, scOwnT, scOwnF; KMap scST, scSF;
  struct ScopeEnt { long long off0, off1; long t0, t1, f0, f1; } *sc; int nSc, capSc;
  long long scOff0; long scT0, scF0; int scRule0;
  char *path;             /* the derivation's file (EXPOUND_SCOPED=3: partitioned when closed) */
} Writer;
static TLS Writer wself = {.lastSkipped = -1, .skipped = -1};
static TLS Writer *wswap = NULL;
#define W (wswap ? wswap : &wself)
static bool scopeTrailer(Writer *w);
static void partitionClosed(Writer *w, bool blocks);
static FILE *openDerivation(const char *path, bool bin);
bool g_ctrace = false;   /* EXPOUND_CTRACE=1: facts and links printed as made (debugging) */
/* the records' writer (format.c), on out; binary unless EXPOUND_DERIVATION_FORMAT=text */
static bool derivationBin(void) {
  static int b = -1;
  if (b < 0) { const char *e = getenv("EXPOUND_DERIVATION_FORMAT"); b = !(e && strcmp(e, "text") == 0);
    if (e && *e && strcmp(e, "text") != 0 && strcmp(e, "binary") != 0) fatal("EXPOUND_DERIVATION_FORMAT: %s (text or binary)", e); }
  return b == 1;
}
/* out set to f, a new file: its rule codes from 0 (bin: the format, as the base's when extending) */
/* a derivation being written: a file, or a worker's records in memory */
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
/* a record's key: two hashes of its kind, payload and children (or premises), and its mark */
static uint64_t hmix(uint64_t h, uint64_t x) { h ^= x + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2); h *= 0xff51afd7ed558ccdULL; return h ^ (h >> 33); }
static uint64_t fnv(uint64_t h, const void *s, size_t n) { const unsigned char *c = s; for (size_t i = 0; i < n; i++) { h ^= c[i]; h *= 0x100000001b3ULL; } return h; }
static void recKey(const Rec *r, int mark, uint64_t *k1, uint64_t *k2) {
  uint64_t a = 0xcbf29ce484222325ULL, b = 0x84222325cbf29ce4ULL;
  bool term = r->k == 't';
  uint64_t v[10] = {(uint64_t)r->k, (uint64_t)r->tk, (uint64_t)(term ? r->a : 0), (uint64_t)(term ? r->b : 0),
                    (uint64_t)(term && r->hasB), (uint64_t)(term ? r->x : 0),
                    (uint64_t)(term ? 0 : r->lhs), (uint64_t)(term ? 0 : r->rhs), (uint64_t)mark, (uint64_t)r->nls};
  for (int i = 0; i < 10; i++) { a = hmix(a, v[i]); b = hmix(b ^ 0x5bd1e995, v[i] * 31 + i); }
  if (r->s) { a = fnv(a, r->s, r->slen); b = fnv(b ^ 1, r->s, r->slen); a = hmix(a, r->slen); }
  if (!term && r->rule) { size_t n = strlen(r->rule); a = fnv(a, r->rule, n); b = fnv(b ^ 2, r->rule, n); }
  for (int i = 0; i < r->nls; i++) { a = hmix(a, (uint64_t)r->ls[i]); b = hmix(b, (uint64_t)r->ls[i] + 7); }
  if (!term) {
    a = hmix(a, (uint64_t)r->naux); for (int i = 0; i < r->naux; i++) { a = hmix(a, (uint64_t)r->aux[i]); b = hmix(b, (uint64_t)r->aux[i] + 11); }
    a = hmix(a, (uint64_t)r->nnums); for (int i = 0; i < r->nnums; i++) { a = hmix(a, (uint64_t)r->nums[i]); b = hmix(b, (uint64_t)r->nums[i] + 13); }
  }
  if (a == UINT64_MAX) a--;
  *k1 = a; *k2 = b;
}
/* EXPOUND_DERIVATION_DEDUP=0: every record written, as before */
static bool dedupOn(void) {
  static int d = -1;
  if (d < 0) { const char *e = getenv("EXPOUND_DERIVATION_DEDUP"); d = !(e && strcmp(e, "0") == 0); }
  return d == 1;
}
static void structReset(Writer *w) {
  if (w->structInit) { km_clear(&w->structT); km_clear(&w->structF); }
  else { km_init(&w->structT, 4096); km_init(&w->structF, 4096); w->structInit = true; }
  w->pendOn = false;
}
/* EXPOUND_SCOPED=1: blocks with their own dedup maps (terms written again); 2: one dedup for all,
   the jobs' extents recorded (a later pass partitions the file, cpart) */
static int scopedMode(void) { static int b = -1; if (b < 0) { const char *e = getenv("EXPOUND_SCOPED"); b = e ? atoi(e) : 0; } return b; }
static bool scopedOn(void) { return scopedMode() != 0; }
static bool wtFind(uint64_t key, uint64_t *v) { return (W->scope && im_find(&W->scT, key, v)) || im_find(&W->writtenT, key, v); }
static void wtIns(uint64_t key, uint64_t v) { if (W->scope) im_update(&W->scT, key, v); else im_insert(&W->writtenT, key, v); }
static void wtUpd(uint64_t key, uint64_t v) { im_update(W->scope ? &W->scT : &W->writtenT, key, v); }
static bool stFind(uint64_t k1, uint64_t k2, uint64_t *v) { return (W->scope && km_find(&W->scST, k1, k2, v)) || km_find(&W->structT, k1, k2, v); }
static void stIns(uint64_t k1, uint64_t k2, uint64_t v) { km_insert(W->scope ? &W->scST : &W->structT, k1, k2, v); }
static bool sfFind(uint64_t k1, uint64_t k2, uint64_t *v) { return (W->scope && km_find(&W->scSF, k1, k2, v)) || km_find(&W->structF, k1, k2, v); }
static void sfIns(uint64_t k1, uint64_t k2, uint64_t v) { km_insert(W->scope ? &W->scSF : &W->structF, k1, k2, v); }
static void textRec(Str *b) { Rec r; memset(&r, 0, sizeof r); r.k = 'x'; r.s = b->s; r.slen = b->n; cw_rec(&W->cw, &r); }

/* the rule for the levels, a derivation's first record, once (docs/format.md) */
static void ruleEntry(void) { Rec r; memset(&r, 0, sizeof r); r.k = 'x'; r.s = mode_entry(); r.slen = strlen(r.s); cw_rec(&W->cw, &r); }

enum { F_EQ, F_TY, F_SUB };   /* F_SUB (the stage model): lhs is a subset of rhs; written as an equation is, told by its rule */
/* need: the last place in the environment's order (CDecl.seq) that a fact rests on, needBy: the fact that names it (noteNeed); in the gaps */
typedef struct {
  uint8_t kind; int needBy;
  const char *rule;
  Term *lhs, *rhs;
  int *prem; int nprem, need;
  Term **aux; int naux;
  int *nums; int nnums;
} Fact;

static TLS Fact *facts = NULL; static TLS Fvs **hyps = NULL;
/* a fact's number in the derivation once written (0: not written). Terms' numbers: writtenT's
   values. The derivation numbers terms and facts in the order written (W->tCount, W->fCount: the last
   ones); a worker's file has the checker's ids instead (W->rawIds: node id + W->tOff, fnum), which the
   merge maps to the derivation's numbers */
static TLS long *writtenF = NULL;
static TLS int nFacts = 0, capFacts = 0;
static TLS IMap eqF, tyF, linkF, reflF, symF, doneDecls, proofT, originM, markM;
/* EXPOUND_DERIVATION_INFER: the typing facts left to the replay (infer, by node: their type not stated) */
static TLS IMap infF;
static TLS long missing = 0, missingShown = 0, written = 0, reused = 0, transReused = 0, dirtyEq = 0;
long derivation_skipped = 0;
/* a fact's number: after workers' facts were merged, the main thread's later facts are numbered
   past theirs (brFrom: the facts made before each merge, brCum: the numbers taken by then) */
static TLS int *brFrom = NULL; static TLS long *brCum = NULL; static TLS int nBr = 0, capBr = 0;
static long fnum(int i) {
  long r = i + W->fOff;
  int lo = 0, hi = nBr;   /* the last break with brFrom < i */
  while (lo < hi) { int m = (lo + hi) / 2; if (brFrom[m] < i) lo = m + 1; else hi = m; }
  return lo > 0 ? r + brCum[lo - 1] : r;
}

static const char *R_REFL = "refl", *R_SYM = "sym", *R_TRANS = "trans", *R_MISSING = "missing", *R_INFER = "infer", *R_INFERU = "inferu", *R_TYOF = "tyof";

void iv_push(IVec *v, int x) {
  if (v->n == v->cap) {
    int nc = v->cap ? 2 * v->cap : 8; int *nv = salloc(nc * sizeof(int));
    if (v->n) memcpy(nv, v->v, v->n * sizeof(int));
    v->v = nv; v->cap = nc;
  }
  v->v[v->n++] = x;
}

bool g_trustModule = false;   /* a "trusted" module of the list: all its declarations done */
/* EXPOUND_ONLY=<name>: that declaration checked, every other one added unchecked (a cone test
   without the cone: the modules as they are, one declaration's check timed and profiled) */
static const char *onlyDecl = NULL; static bool onlyRead = false;
bool derivation_isDone(const char *name) {
  if (g_worker) return false;   /* the main thread queued it to be checked */
  if (!onlyRead) { onlyDecl = getenv("EXPOUND_ONLY"); onlyRead = true; }
  if (onlyDecl) return strcmp(name, onlyDecl) != 0;
  /* a trusted module's declarations are added unchecked, with a derivation or without */
  return g_trustModule || (derivation_on && im_find(&doneDecls, (uint64_t)name_intern(name), NULL));
}
static inline uint64_t key(Term *a, Term *b) { return pair_key(a->id, b->id); }
static inline Fact *fact(int i) { return &facts[i]; }

/* a term's free variables as the derivation has them: variable nodes, an id with a type (the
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
Fvs *derivation_vars(Term *t) {
  if (!varsInit) { im_init(&varsM, 4096); im_init(&nodeVarM, 4096); varsInit = true; }
  bool was = g_fvs_scratch; g_fvs_scratch = false;
  Fvs *r = vars0(t);
  g_fvs_scratch = was;
  return r;
}

/* the variables the rule of a fact binds */
static Fvs *hypsOf(const Fact *f) {
  /* an inferred typing: its premises are of subterms, under the term's binders */
  if (f->kind == F_TY && (f->rule == R_INFER || f->rule == R_INFERU)) return fvs_union(derivation_vars(f->lhs), derivation_vars(f->rhs));
  Fvs *h = NULL;
  for (int k = 0; k < f->nprem; k++) h = fvs_union(hyps[f->prem[k]], h);
  if ((f->kind == F_SUB && (strcmp(f->rule, "subPi") == 0 || strcmp(f->rule, "subStage") == 0)) || (f->kind == F_EQ && strcmp(f->rule, "stageEq") == 0) || (f->kind == F_EQ && (strcmp(f->rule, "binder") == 0 || strcmp(f->rule, "eta") == 0))) {
    for (int k = 0; k < f->naux; k++) h = removeVarId(varId(f->aux[k]), h);
  } else if (f->kind == F_TY && (strcmp(f->rule, "lam") == 0 || strcmp(f->rule, "pi") == 0 || strcmp(f->rule, "let") == 0)) {
    Term *l = f->lhs;
    if (l->kind == K_LAM || l->kind == K_PI || l->kind == K_LET) h = removeVarId(varId(l->u.c.a), h);
  }
  return fvs_union(fvs_union(derivation_vars(f->lhs), derivation_vars(f->rhs)), h);
}

/* the facts' own arrays (premises, auxiliary terms, numbers): in blocks that end with the module
   when the facts do (EXPOUND_DERIVATION_FORGET), else kept. From the stage tree */
typedef struct FBlock { struct FBlock *next; size_t used, size; } FBlock;
static TLS FBlock *fblocks = NULL;
/* the derivation's memory (fact blocks and the fact arrays), counted in the heap limit (tick_check) */
size_t g_derivation_bytes = 0;
static void *falloc(size_t n) {
  n = (n + 15) & ~(size_t)15;
  if (!fblocks || fblocks->size - fblocks->used < n) {
    size_t sz = n > (1u << 22) ? n : (1u << 22);
    FBlock *b = xmalloc(sizeof(FBlock) + sz); b->next = fblocks; b->used = 0; b->size = sz; fblocks = b;
    ATOMIC_ADD(g_derivation_bytes, sizeof(FBlock) + sz); g_my_bytes += (long)(sizeof(FBlock) + sz);
  }
  void *r = (char *)(fblocks + 1) + fblocks->used; fblocks->used += n; return r;
}
static void ffreeAll(void) { while (fblocks) { FBlock *b = fblocks; fblocks = b->next; ATOMIC_SUB(g_derivation_bytes, sizeof(FBlock) + b->size); g_my_bytes -= (long)(sizeof(FBlock) + b->size); free(b); } }
/* EXPOUND_DERIVATION_STATS: the facts made, by rule (printed with the derivation's summary) */
static TLS int statsOn = -1; static TLS const char *statRule[256]; static TLS long statN[256]; static TLS int nStat;
static void statCount(const char *rule) {
  for (int k = 0; k < nStat; k++) if (statRule[k] == rule) { statN[k]++; return; }
  if (nStat < 256) { statRule[nStat] = rule; statN[nStat++] = 1; }
}
static TLS IMap subF; static TLS bool subInit = false;   /* the subset facts of the rule "sub", by their ends */
static int fnew(int kind, const char *rule, Term *lhs, Term *rhs, const int *prem, int np, Term **aux, int naux, const int *nums, int nnums) {
  nFacts++;
  if (statsOn < 0) statsOn = getenv("EXPOUND_DERIVATION_STATS") ? 1 : 0;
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
    ATOMIC_ADD(g_derivation_bytes, (size_t)(nc - capFacts) * (sizeof(Fact) + sizeof(Fvs *) + sizeof(long))); g_my_bytes += (long)((size_t)(nc - capFacts) * (sizeof(Fact) + sizeof(Fvs *) + sizeof(long)));
    capFacts = nc;
  }
  Fact *f = &facts[nFacts];
  f->kind = kind; f->rule = rule; f->lhs = lhs; f->rhs = rhs; f->need = 0; f->needBy = 0;
  f->nprem = np; f->prem = np ? falloc(np * sizeof(int)) : NULL; if (np) memcpy(f->prem, prem, np * sizeof(int));
  f->naux = naux; f->aux = naux ? falloc(naux * sizeof(Term *)) : NULL; if (naux) memcpy(f->aux, aux, naux * sizeof(Term *));
  f->nnums = nnums; f->nums = nnums ? falloc(nnums * sizeof(int)) : NULL; if (nnums) memcpy(f->nums, nums, nnums * sizeof(int));
  bool dirty;
  {
    size_t m = smark(); bool was = g_fvs_scratch; g_fvs_scratch = true;
    Fvs *h = hypsOf(f);
    /* a chain through terms with variables its ends do not have (union-find links): kept for
       the links, never looked up for its ends, whose context may not have those variables */
    dirty = kind != F_TY && !fvs_subset(h, fvs_union(derivation_vars(lhs), derivation_vars(rhs)));
    g_fvs_scratch = was;
    bool shared = h == NULL || h == derivation_vars(lhs) || h == derivation_vars(rhs);
    for (int k = 0; k < np && !shared; k++) shared = h == hyps[prem[k]];
    hyps[nFacts] = shared ? h : fvs_copy(h);
    srelease(m);
  }
  if (rule == R_MISSING) ;   /* not for a lookup: the conversion may still be made (missF, repair) */
  else if (kind == F_EQ) { if (!dirty) im_update(&eqF, key(lhs, rhs), nFacts); else dirtyEq++; }
  else if (kind == F_SUB) { if (strcmp(rule, "sub") == 0 && !dirty) { if (!subInit) { im_init(&subF, 256); subInit = true; } im_update(&subF, key(lhs, rhs), nFacts); } }
  else if (rule != R_INFERU && rule != R_TYOF) im_update(&tyF, lhs->id, nFacts);
  return nFacts;
}

int derivation_refl(Term *t) {
  uint64_t v;
  if (im_find(&reflF, t->id, &v)) return (int)v;
  int i = fnew(F_EQ, R_REFL, t, t, NULL, 0, NULL, 0, NULL, 0);
  im_insert(&reflF, t->id, i);
  return i;
}
static bool isRefl(int i) { return facts[i].rule == R_REFL; }

int derivation_sym(int i) {
  if (isRefl(i)) return i;
  uint64_t v;
  if (im_find(&symF, i, &v)) return (int)v;
  Fact *f = fact(i);
  int j = f->rule == R_SYM ? f->prem[0] : fnew(F_EQ, R_SYM, f->rhs, f->lhs, &i, 1, NULL, 0, NULL, 0);
  im_insert(&symF, i, j);
  return j;
}

/* the equations asked for without a reason, by their ends: most are asked for by a conversion
   that is itself under way (tc.c, defeqCycle: a subterm's typing asks for the conversion that is
   being made around it), and have one once it ends: repair */
static TLS IMap missF; static TLS bool missInit = false;
int derivation_miss(const char *rule, Term *a, Term *b) {
  missing++;
  if (missingShown < 20) {
    missingShown++;
    char *x = term_str(5, a), *y = term_str(5, b);
    printf("    [derivation] no fact for %s: %s  ==  %s\n", rule, x, y);
    free(x); free(y);
  }
  int i = fnew(strcmp(rule, "type") == 0 ? F_TY : F_EQ, R_MISSING, a, b, NULL, 0, NULL, 0, NULL, 0);
  if (strcmp(rule, "type") != 0) { if (!missInit) { im_init(&missF, 64); missInit = true; } im_update(&missF, key(a, b), i); }
  return i;
}

bool derivation_find(Term *a, Term *b, int *res) {
  if (a == b) { *res = derivation_refl(a); return true; }
#ifdef TEST_NO_REASON   /* tests/missing.sh: no fact is found for the constant noReason */
  for (int k = 0; k < 2; k++) { Term *h = k ? b : a; while (h->kind == K_APP) h = h->u.c.a; if (h->kind == K_CONST && strcmp(name_str(h->x), "noReason") == 0) return false; }
#endif
  uint64_t v;
  if (im_find(&eqF, key(a, b), &v)) { *res = (int)v; return true; }
  if (im_find(&eqF, key(b, a), &v)) { *res = derivation_sym((int)v); return true; }
  return false;
}
/* the fact of a conversion made. The terms asked for can be others than those converted (a type
   inferred anew meanwhile, a reduction kept without its fact): converted once more then, and
   inside such a repeat only so deep, as one could ask for itself */
static TLS int getAgain = 0;
static TLS long repeated = 0;
int derivation_get(Term *a, Term *b) {
  int i;
  if (derivation_find(a, b, &i)) return i;
  { uint64_t v; if (missInit && im_find(&missF, key(a, b), &v)) return (int)v; }
  if (getAgain < 16) {
    Handler h; volatile bool ok = false;
    getAgain++; repeated++;
    if (TRY(h)) { ok = defeq(a, b); try_pop(&h); }
    else { getAgain--; rethrow(); }
    getAgain--;
    if (ok && derivation_find(a, b, &i)) return i;
    getAgain++; bool via = stageVia(a, b); getAgain--;
    if (via && derivation_find(a, b, &i)) return i;
  }
  return derivation_miss("equation", a, b);
}

int derivation_trans(const int *l, int n) {
  if (n == 0) raise_fail("Derivation.trans");
  size_t m = smark();
  int *l2 = salloc(n * sizeof(int)); int k = 0;
  for (int i = 0; i < n; i++) if (!isRefl(l[i])) l2[k++] = l[i];
  int r;
  if (k == 0) r = l[0];
  else if (k == 1) r = l2[0];
  else {
    Term *a = facts[l2[0]].lhs, *c = facts[l2[k - 1]].rhs;
    if (a == c) r = derivation_refl(a);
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
int derivation_chain(Term **l, int n) {
  if (n <= 1) return derivation_refl(l[0]);
  size_t m = smark();
  int *ps = salloc((n - 1) * sizeof(int));
  for (int i = 0; i + 1 < n; i++) ps[i] = derivation_get(l[i], l[i + 1]);
  int r = derivation_trans(ps, n - 1);
  srelease(m);
  return r;
}

int derivation_eq(const char *rule, Term *a, Term *b, const int *prem, int np, Term **aux, int naux, const int *nums, int nnums) {
  if (a == b) return derivation_refl(a);
  return fnew(F_EQ, rule, a, b, prem, np, aux, naux, nums, nnums);
}
int derivation_sub(const char *rule, Term *a, Term *b, const int *prem, int np, Term **aux, int naux) {
  return fnew(F_SUB, rule, a, b, prem, np, aux, naux, NULL, 0);
}
bool derivation_findSub(Term *a, Term *b, int *res) {
  uint64_t v;
  if (subInit && im_find(&subF, key(a, b), &v)) { *res = (int)v; return true; }
  return false;
}
void derivation_typing(const char *rule, Term *t, Term *ty, const int *prem, int np) {
  fnew(F_TY, rule, t, ty, prem, np, NULL, 0, NULL, 0);
}
/* a typing the replay infers from t's structure; the premises are the typings of the subterms
   whose own step needs a conversion (or whose subterms do). ty NULL: its type not stated (inferu,
   written with t itself as its type), for the premises of other inferred typings */
/* t's inferred typing, its type not stated, if it is made already */
bool derivation_inferKnown(Term *t, int *i) {
  uint64_t v;
  if (!im_find(&infF, t->id, &v)) return false;
  *i = (int)v; return true;
}
int derivation_infer(Term *t, Term *ty, const int *prem, int np) {
  uint64_t v;
  if (!ty) {
    if (im_find(&infF, t->id, &v)) return (int)v;
    int i = fnew(F_TY, R_INFERU, t, t, prem, np, NULL, 0, NULL, 0);
    im_insert(&infF, t->id, i);
    return i;
  }
  return fnew(F_TY, R_INFER, t, ty, prem, np, NULL, 0, NULL, 0);
}
/* EXPOUND_DERIVATION_TYOF: the type of an application that an inferred typing goes through, where the
   replay would have to make it by a substitution. Not a step: the replay's own step states this
   type, and is checked. It is a premise of an inferred typing until it is written, then left out */
int derivation_tyOfHint(Term *t, Term *ty) { return fnew(F_TY, R_TYOF, t, ty, NULL, 0, NULL, 0, NULL, 0); }
void derivation_markProof(Term *t) { im_update(&proofT, t->id, 1); }
/* a node made by instantiating level parameters, and the node it came from (the first) */
void derivation_levelOrigin(Term *inst, Term *generic) {
  if (!im_find(&originM, inst->id, NULL)) im_insert(&originM, inst->id, (uint64_t)(uintptr_t)generic);
}
bool derivation_hasOrigin(Term *t) { return im_find(&originM, t->id, NULL); }
/* whether a proof is read as 0 (the derivation's p): a proof whose level instance's origin is
   not one would make the origin's translation (a definition c_T, c_V with the levels as
   parameters) differ from the instance's; such a proof is written q, not read as 0 */
/* the same answer without inference for most nodes, which are no proofs: a term whose type, as its
   head's type has it before its arguments are put in, is in a sort that is at no level Prop.
   (Inferring the type of every node written, only for this mark, was 29% of a run.) */
static bool neverZero(Level *l) {
  switch (l->kind) {
    case L_SUCC: return true;
    case L_MAX: return neverZero(l->a) || neverZero(l->b);
    case L_IMAX: return neverZero(l->b);
    default: return false;
  }
}
/* the type of a head applied to n arguments (these not put in), NULL if that takes reduction */
static Term *resultTy(Term *ty, int n) {
  for (; n > 0; n--) { if (ty->kind != K_PI) return NULL; ty = ty->u.c.b; }
  return ty;
}
static Term *spineTy(Term *t) {
  int n = 0;
  while (t->kind == K_APP) { t = t->u.c.a; n++; }
  if (t->kind == K_CONST) { CDecl *d = lookup(t->x); return d ? resultTy(d->ty, n) : NULL; }
  if (t->kind == K_VAR && !varValOpt(t)) return resultTy(varTy(t), n);
  return NULL;
}
static bool typeNotProp(Term *T) {
  for (;;) switch (T->kind) {
    case K_PI: case K_LET: T = T->u.c.b; continue;
    case K_SORT: return true;
    case K_VAR: case K_CONST: case K_APP: {
      Term *S = spineTy(T);
      return S && S->kind == K_SORT && neverZero(S->u.l);
    }
    default: return false;
  }
}
static bool surelyNoProof(Term *t) {
  while (t->kind == K_LAM || t->kind == K_LET) t = t->u.c.b;
  if (t->kind == K_SORT || t->kind == K_PI || t->kind == K_LIT) return true;
  Term *T = spineTy(t);
  return T && typeNotProp(T);
}
static bool zeroProof(Term *t) {
  uint64_t v;
  if (im_find(&markM, t->id, &v)) return v == 1;
  bool r;
  /* a projection is not read as 0: a field's type names the fields before it by their
     projections (the structure's definition), a proof field's too; it is small */
  if (!(t->kind == K_APP || t->kind == K_LAM || t->kind == K_LET)) r = false;
  else if (surelyNoProof(t)) r = false;
  else {
    derivation_typeOf(t);
    /* a proof without a typing fact (its type cached before the derivation) is one too: the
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
bool derivation_isZeroProof(Term *t) { return zeroProof(t); }
/* the type a typing fact gives (NULL if the fact is not at hand) */
/* a typing passed on by a reduction (inheritTy) */
bool derivation_isSub(int i) { return i > 0 && i <= nFacts && facts[i].kind == F_SUB; }
bool derivation_isConv(int i) { return i > 0 && i <= nFacts && facts[i].kind == F_TY && strcmp(facts[i].rule, "conv") == 0; }
Term *derivation_tyOfFact(int i) { return i > 0 && i <= nFacts && facts[i].kind == F_TY ? facts[i].rhs : NULL; }
/* t's typing fact for lookups: i again (tc.c, tyDerivation: after a typing at another type was made) */
void derivation_tySet(Term *t, int i) { im_update(&tyF, t->id, (uint64_t)i); }
bool derivation_tyKnown(Term *t, int *res) {
  uint64_t v; if (im_find(&tyF, t->id, &v)) { *res = (int)v; return true; } return false;
}
void derivation_via(Term *a, Term *b, Term *a1, Term *b1) {
  if (derivation_on && a != b) {
    int l[3]; l[0] = derivation_get(a, a1); l[1] = derivation_get(a1, b1); l[2] = derivation_get(b1, b);
    derivation_trans(l, 3);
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
  else { int ls[2]; ls[0] = l; ls[1] = path_from(t, p, rep, parentOf); f = derivation_trans(ls, 2); }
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
        int f2 = derivation_trans(ls, 2);
        pathM_update(x, l, rep, f2);
        return f2;
      }
      return path_compute(t, x, p, l, rep, parentOf);
    }
    return path_compute(t, x, p, l, rep, parentOf);
  }
  if (hp) return derivation_miss("union-find link", t, t);
  return derivation_refl(t);
}
static int path(Term *t, ParentFn parentOf) {
  uint32_t x = t->id, rep = x, q;
  while (parentOf(rep, &q)) rep = q;
  if (rep == x) return derivation_refl(t);
  return path_from(t, x, rep, parentOf);
}
void derivation_link(uint32_t a, Term *t, Term *s, ParentFn parentOf) {
  if (!derivation_on) return;
  if (g_ctrace) printf("LINK %u %u %u\n", a, t->id, s->id);
  int l[3];
  l[0] = derivation_sym(path(t, parentOf));
  l[1] = derivation_get(t, s);
  l[2] = path(s, parentOf);
  im_update(&linkF, a, derivation_trans(l, 3));
}
static Fvs *pathHyps(Term *t, ParentFn parentOf) {
  Fvs *acc = NULL; uint32_t x = t->id, p; uint64_t i;
  while (parentOf(x, &p) && im_find(&linkF, x, &i)) { acc = fvs_union(hyps[i], acc); x = p; }
  return acc;
}
/* repAll's path compression in ufC: the link fact of x becomes x == p's parent (cert.sml compress) */
void derivation_compress(uint32_t x, uint32_t p) {
  uint64_t a, b;
  if (!derivation_on) return;
  if (im_find(&linkF, x, &a) && im_find(&linkF, p, &b)) {
    int l[2]; l[0] = (int)a; l[1] = (int)b;
    im_update(&linkF, x, (uint64_t)derivation_trans(l, 2));
  }
}

/* a fact t == s already made, whose hypotheses are among t's and s's variables (as
   derivation_sameClass asks of a union-find path) */
bool derivation_known(Term *t, Term *s) {
  if (!derivation_on) return false;
  int i; if (!derivation_find(t, s, &i)) return false;
  if (facts[i].rule == R_MISSING) return false;
  size_t m = smark(); bool was = g_fvs_scratch; g_fvs_scratch = true;
  bool sub = fvs_subset(hyps[i], fvs_union(derivation_vars(t), derivation_vars(s)));
  g_fvs_scratch = was; srelease(m);
  return sub;
}
bool derivation_sameClass(Term *t, Term *s, ParentFn parentOf) {
  if (!derivation_on) return true;
  if (g_ctrace) printf("SAME %u %u\n", t->id, s->id);
  size_t m = smark(); bool was = g_fvs_scratch; g_fvs_scratch = true;
  Fvs *h = fvs_union(pathHyps(t, parentOf), pathHyps(s, parentOf));
  bool sub = fvs_subset(h, fvs_union(derivation_vars(t), derivation_vars(s)));
  g_fvs_scratch = was; srelease(m);
  if (!sub) return false;
  int l[2]; l[0] = path(t, parentOf); l[1] = derivation_sym(path(s, parentOf));
  derivation_trans(l, 2);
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
  if (!im_find(&W->writtenT, t->id, &v) || v == 0) fatal("derivation: term %u used before it is written", t->id);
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
  /* a theorem's constant is a proof read as 0 too: marked, so that a term with it and the same
     term with 0 for it (a type read back from a definition on the replay's side) are one to a reader */
  if (t->kind == K_CONST) { CDecl *cd = lookup(t->x); if (cd && cd->kind == C_THM) zero = true; }
  bool marked = zero || (proofKind && im_find(&proofT, t->id, NULL));
  Rec r; memset(&r, 0, sizeof r);
  r.k = 't'; r.tk = t->kind;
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
  uint64_t k1 = 0, k2 = 0, have;
  bool dd = !W->rawIds && dedupOn();
  if (dd) {
    if (!W->structInit) structReset(W);
    /* one node for a term whether it is known as a proof not read as 0 (q) or not: a reader takes both the same */
    recKey(&r, zero ? 'p' : 0, &k1, &k2);
    if (km_find(&W->structT, k1, k2, &have)) {
      im_update(&W->writtenT, t->id, have); W->dedupT++;
      if (lit) { void (*fr)(void *, size_t); mp_get_memory_functions(NULL, NULL, &fr); fr(lit, strlen(lit) + 1); }
      return;
    }
  }
  if (!W->rawIds) im_update(&W->writtenT, t->id, (uint64_t)++W->tCount);
  r.id = tidS(t);
  if (dd) km_insert(&W->structT, k1, k2, (uint64_t)r.id);
  cw_rec(&W->cw, &r);
  if (lit) { void (*fr)(void *, size_t); mp_get_memory_functions(NULL, NULL, &fr); fr(lit, strlen(lit) + 1); }
  if (marked) {
    Rec m; memset(&m, 0, sizeof m); m.k = zero ? 'p' : 'q'; m.id = tidS(t); cw_rec(&W->cw, &m);
  }
}

/* What a derivation leaves out, as the replay has it without (format.c, "left out"):
   - refl: a premise that is t == t is written as the term (PREM_REFL);
   - inferu, and the premises of infer: a typing inferred from a term's structure rests on the typings
     of subterms whose own step took a conversion; a reader takes for a subterm the first typing
     fact of it in the derivation that is neither inferred nor a conversion (its own typing). Only a
     premise that is another fact than that one is written; an inferu without any is not.
   A fact's number in a worker's records or in writtenF is then PREM_NONE (left out) or PREM_REFL. */
#define PREM_NONE (-1L)
#define PREM_REFL(t) (-(t) - 1)      /* t >= 1 */
static bool ruleIs(const char *r, const char *c) { return r == c || strcmp(r, c) == 0; }
static bool inferRule(const char *r) { return ruleIs(r, R_INFER) || ruleIs(r, R_INFERU); }
static void ownReset(Writer *w) {
  if (w->ownInit) { im_clear(&w->ownT); im_clear(&w->ownF); }
  else { im_init(&w->ownT, 1024); im_init(&w->ownF, 1024); w->ownInit = true; }
}
/* a fact about to be written (its terms and premises the derivation's numbers): true if it is
   left out, *num what stands for it; its premises cut to those written */
static bool leaveOut(Rec *r, long *p, long *num) {
  if (ruleIs(r->rule, R_REFL) && r->lhs == r->rhs) { *num = PREM_REFL(r->lhs); W->leftRefl++; return true; }
  if (!inferRule(r->rule)) {
    for (int k = 0; k < r->nls; k++) if (p[k] == PREM_NONE) fatal("derivation: a premise of %s left out", r->rule);
    return false;
  }
  int n = 0;
  /* a derivation partitioned into blocks (EXPOUND_SCOPED=3): own typings stated, so that what a
     fact rests on is in its records (part.c moves records between the kept part and blocks) */
  bool keepOwn = scopedMode() == 3;
  for (int k = 0; k < r->nls; k++)
    if (p[k] != PREM_NONE && (keepOwn || !(p[k] > 0 && ((W->scope && im_find(&W->scOwnF, (uint64_t)p[k], NULL)) || (W->ownInit && im_find(&W->ownF, (uint64_t)p[k], NULL)))))) p[n++] = p[k];
  r->nls = n;
  if (n == 0 && ruleIs(r->rule, R_INFERU)) { *num = PREM_NONE; W->leftInfer++; return true; }
  return false;
}
/* a declaration's root: a fact's number, or =t */
static void rootNum(Str *b, long n) {
  if (n == PREM_NONE) fatal("derivation: a root left out");
  if (n < 0) str_addf(b, "=%ld", -n - 1); else str_addf(b, "%ld", n);
}
/* a fact written under a new number */
static void ownNote(const Rec *r) {
  if (r->k != 'y' || inferRule(r->rule) || ruleIs(r->rule, R_TYOF) || ruleIs(r->rule, "conv") || ruleIs(r->rule, "tyconv")) return;
  if (!W->ownInit) ownReset(W);
  if (im_find(&W->ownT, (uint64_t)r->lhs, NULL)) return;
  if (W->scope) {
    if (im_find(&W->scOwnT, (uint64_t)r->lhs, NULL)) return;
    im_insert(&W->scOwnT, (uint64_t)r->lhs, (uint64_t)r->id); im_insert(&W->scOwnF, (uint64_t)r->id, 1);
    return;
  }
  im_insert(&W->ownT, (uint64_t)r->lhs, (uint64_t)r->id); im_insert(&W->ownF, (uint64_t)r->id, 1);
}

/* facts without a reason written into a derivation, which the replay will reject: by this
   thread, and by all */
static TLS long missingWritten = 0; static TLS int lastMissing = 0;
long g_missingWritten = 0;

/* Before a declaration is written: the facts without a reason that its roots rest on, each given
   the fact of its equation if there is one now (or the conversion is made, none being under way),
   as long as that does not rest on it in turn. writeFact then takes that one's number for it */
static TLS IMap repairM; static TLS bool repairInit = false;
static TLS long repaired = 0;
static int repairOf(int i) { uint64_t v; return repairInit && im_find(&repairM, (uint64_t)i, &v) ? (int)v : 0; }
/* the facts i0 rests on, not yet written: those without a reason into out; target met: *hit.
   A fact given another is gone through as that one */
static void restsOn(const int *i0, int n0, int target, bool *hit, IVec *out) {
  IMap seen; im_init(&seen, 1024);
  int cap = 1024, n = 0; int *st = xmalloc(cap * sizeof(int));
  for (int k = 0; k < n0; k++) { if (n == cap) { cap *= 2; st = xrealloc(st, cap * sizeof(int)); } st[n++] = i0[k]; }
  while (n > 0) {
    int i = st[--n];
    if (i == target) { *hit = true; break; }
    if (writtenF[i] || im_find(&seen, (uint64_t)i, NULL)) continue;
    im_insert(&seen, (uint64_t)i, 1);
    int r = repairOf(i);
    if (r) { if (n == cap) { cap *= 2; st = xrealloc(st, cap * sizeof(int)); } st[n++] = r; continue; }
    Fact *f = fact(i);
    if (f->rule == R_MISSING && out) iv_push(out, i);
    if (n + f->nprem > cap) { while (n + f->nprem > cap) cap *= 2; st = xrealloc(st, cap * sizeof(int)); }
    for (int k = 0; k < f->nprem; k++) st[n++] = f->prem[k];
  }
  free(st); im_free(&seen);
}
static void repair(const int *roots, int nroots) {
  if (!missInit || im_count(&missF) == 0) return;
  if (!repairInit) { im_init(&repairM, 64); repairInit = true; }
  for (int round = 0; round < 8; round++) {
    size_t m = smark();
    IVec miss = {0}; bool hit = false, some = false;
    restsOn(roots, nroots, -1, &hit, &miss);
    for (int k = 0; k < miss.n; k++) {
      int i = miss.v[k]; Fact *f = fact(i); Term *a = f->lhs, *b = f->rhs;
      if (f->kind != F_EQ) continue;
      int j;
      if (!derivation_find(a, b, &j) && !((defeq(a, b) || stageVia(a, b)) && derivation_find(a, b, &j))) continue;
      if (fact(j)->rule == R_MISSING) continue;
      bool back = false;
      restsOn(&j, 1, i, &back, NULL);
      if (back) continue;
      im_insert(&repairM, (uint64_t)i, (uint64_t)j); repaired++; some = true;
    }
    srelease(m);
    if (!some) break;
  }
}

/* A step without a reason, which no checker reads: the declaration fails, before anything of it is written */
static void refuseMissing(int i, int n) {
  Fact *f = fact(i); char *x = term_str(5, f->lhs), *y = term_str(5, f->rhs); Str b; str_init(&b);
  str_addf(&b, "no reason: the derivation has %d steps without one: %s %s %s", n, x, f->kind == F_TY ? ":" : "==", y); free(x); free(y);
  raise_type(b.s);
}
static void checkMissing(const int *roots, int nroots) {
  if (missing == 0) return;
  IVec miss = {0}; bool hit = false; restsOn(roots, nroots, -1, &hit, &miss);
  if (miss.n > 0) refuseMissing(miss.v[0], miss.n);
}

/* What a fact rests on must come before the declaration that uses it, or its proof could be a circle that no step shows. The rules that rest
   on theorems: nat, whose theorems the fact does not name (natops.h); eqn and thmEq, whose theorem is with it; const, any constant. The other
   rules (proof irrelevance, eta, the unit, Quot, iota of the types that the model has, literals) are the model's own: they rest on no theorem
   of the export, only on constants that the fact's terms name, and these came first. */
static int needOf(const Fact *f, int *c) {
  Term *t = NULL; *c = -1;
  if (ruleIs(f->rule, "nat")) t = f->lhs; else if (ruleIs(f->rule, "eqn") || ruleIs(f->rule, "thmEq")) t = f->naux ? f->aux[0] : NULL; else if (ruleIs(f->rule, "const")) t = f->lhs;
  while (t && t->kind == K_APP) t = t->u.c.a;
  if (!t || t->kind != K_CONST) return 0;
  if (ruleIs(f->rule, "nat")) return tc_natOpSeq(t->x, c);
  CDecl *d = lookup(t->x); *c = t->x; return d ? (int)d->seq : INT_MAX;
}
static void f_same(int i, int r) { fact(i)->need = fact(r)->need; fact(i)->needBy = fact(r)->needBy; }
/* when it is written, its premises are */
static void noteNeed(int i) {
  Fact *f = fact(i); int c; f->need = needOf(f, &c); f->needBy = i;
  for (int k = 0; k < f->nprem; k++) { Fact *p = fact(f->prem[k]); if (p->need > f->need) { f->need = p->need; f->needBy = p->needBy; } }
}
static void checkOrder(long self, const int *roots, int nroots) {
  for (int k = 0; k < nroots; k++) {
    Fact *f = fact(roots[k]); if (f->need < self) continue;
    int c; Fact *g = fact(f->needBy); needOf(g, &c); Term *h = g->lhs; while (h->kind == K_APP) h = h->u.c.a;
    Str b; str_init(&b);
    str_addf(&b, "circular: the rule %s", g->rule); if (h->kind == K_CONST && h->x != c) str_addf(&b, " of %s", name_str(h->x));
    str_addf(&b, " rests on %s, which %s", c >= 0 ? name_str(c) : "?", f->need == INT_MAX ? "is not there" : f->need == self ? "is this declaration" : "comes after this declaration");
    raise_type(b.s);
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
    { int r = repairOf(i);
      if (r) {
        if (writtenF[r]) { writtenF[i] = writtenF[r]; f_same(i, r); continue; }
        if (n + 2 > cap) { cap *= 2; st = xrealloc(st, cap * sizeof(int)); }
        st[n++] = e; st[n++] = 2 * r; continue;
      } }
    Fact *f = fact(i);
    if (expanded) {
      /* writing a term may infer its type, making facts: f is fetched again */
      term(f->lhs); f = fact(i); term(f->rhs); f = fact(i);
      for (int k = 0; k < f->naux; k++) { term(f->aux[k]); f = fact(i); }
      written++; noteNeed(i);
      if (f->rule == R_MISSING) { missingWritten++; lastMissing = i; ATOMIC_ADD(g_missingWritten, 1); }
      if (!writing()) { writtenF[i] = W->rawIds ? fnum(i) : ++W->fCount; continue; }
      {
        Rec r; memset(&r, 0, sizeof r);
        r.k = f->kind != F_TY ? 'e' : 'y'; r.rule = f->rule; r.lhs = tidS(f->lhs); r.rhs = tidS(f->rhs);
        long *p = lb(0, f->nprem), *a = lb(1, f->naux), *nu = lb(2, f->nnums);
        for (int k = 0; k < f->nprem; k++) p[k] = writtenF[f->prem[k]];
        for (int k = 0; k < f->naux; k++) a[k] = tidS(f->aux[k]);
        for (int k = 0; k < f->nnums; k++) nu[k] = f->nums[k];
        r.ls = p; r.nls = f->nprem; r.aux = a; r.naux = f->naux; r.nums = nu; r.nnums = f->nnums;
        if (W->rawIds) writtenF[i] = fnum(i);
        else {
          uint64_t k1 = 0, k2 = 0, have;
          bool dd = dedupOn();
          if (leaveOut(&r, p, &writtenF[i])) continue;
          if (dd) {
            if (!W->structInit) structReset(W);
            recKey(&r, 0, &k1, &k2);
            if (km_find(&W->structF, k1, k2, &have)) { writtenF[i] = ruleIs(r.rule, R_TYOF) ? PREM_NONE : (long)have; W->dedupF++; continue; }
          }
          writtenF[i] = ++W->fCount;
          if (dd) km_insert(&W->structF, k1, k2, (uint64_t)writtenF[i]);
        }
        r.id = writtenF[i];
        if (!W->rawIds && ruleIs(r.rule, R_TYOF)) writtenF[i] = PREM_NONE;
        if (!W->rawIds) ownNote(&r);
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

void derivation_decl(const char *name, const char *kind, const int *lps, int nlps, Term *ty, Term *value, const int *roots, int nroots) {
  if (!derivation_on) return;
  long miss0 = missingWritten;
  repair(roots, nroots);
  checkMissing(roots, nroots);
  for (int k = 0; k < nroots; k++) writeFact(roots[k]);
  { CDecl *own = lookup(name_intern(name)); checkOrder(own && own->seq > 0 ? own->seq : declSeqNext(), roots, nroots); }
  if (missingWritten > miss0) {   /* made while its terms were written */
    printf("    [derivation] %s: %ld facts MISSING in its derivation\n", name, missingWritten - miss0); fflush(stdout);
    refuseMissing(lastMissing, (int)(missingWritten - miss0));
  }
  term(ty); if (value) term(value);
  Str b; str_init(&b);
  str_add(&b, "(d "); sqstr(&b, name); str_addf(&b, " %s (", kind);
  for (int k = 0; k < nlps; k++) { if (k) str_add(&b, " "); sqstr(&b, name_str(lps[k])); }
  str_addf(&b, ") %ld", tidS(ty));
  if (value) str_addf(&b, " %ld", tidS(value));
  str_add(&b, " (");
  for (int k = 0; k < nroots; k++) {
    if (k) str_add(&b, " ");
    rootNum(&b, writtenF[roots[k]]);
  }
  /* then the statement's place in the environment's order (CDecl.seq): a theorem's statement
     came before its proof (checked by a worker); a definition is recorded before it is added,
     and takes the next place */
  CDecl *cd = lookup(name_intern(name));
  str_addf(&b, ") %ld)", cd && cd->seq > 0 ? cd->seq : declSeqNext());
  textRec(&b); str_free(&b);
}

/* after the declaration of an inductive type, a constructor or a recursor: what its type does not say
   (docs/format.md). d: as the loader has checked it */
void derivation_struct(const char *name, const CDecl *d) {
  if (!derivation_on) return;
  Str b; str_init(&b); str_add(&b, "(i "); sqstr(&b, name);
  if (d->kind == C_IND) {
    str_addf(&b, " ind %d %d (", d->np, d->ni);
    for (int k = 0; k < d->nctors; k++) { if (k) str_add(&b, " "); sqstr(&b, name_str(d->ctors[k])); }
    str_addf(&b, ") %d)", d->isRec ? 1 : 0);
  } else if (d->kind == C_CTOR) { str_add(&b, " ctor "); sqstr(&b, name_str(d->ind)); str_addf(&b, " %d %d)", d->np, d->nf); }
  else if (d->kind == C_REC) str_addf(&b, " rec %d %d %d %d %d)", d->np, d->ni, d->nmot, d->nmin, d->k ? 1 : 0);
  else fatal("derivation: %s is no inductive type, constructor or recursor", name);
  textRec(&b); str_free(&b);
}

/* a derivation to append to: its declarations, and the numbers past its own */
static long numAt(const char *l, size_t i) {
  long n = 0; bool any = false;
  while (l[i] >= '0' && l[i] <= '9') { n = n * 10 + (l[i] - '0'); i++; any = true; }
  return any ? n : 0;
}
static void bump(long *r, long n) { if (n >= *r) *r = n + 1; }
static void scanLine(const char *line);
static char *baseEntry = NULL;   /* the base's rule */
static void scan(const char *path) {
  if (derivation_is_binary(path)) {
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
    if (mode_isEntry(line, strlen(line))) { free(baseEntry); baseEntry = xstrdup(line); baseEntry[strcspn(baseEntry, "\r\n")] = 0; }
    else if (strncmp(line, "(l ", 3) == 0) bump(&W->lOff, numAt(line, 3));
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

/* EXPOUND_DERIVATION_BASE=<derivation> (run.sh sets it with EXPOUND_DERIVATION_REUSE=1): its declarations
   are done and its numbers taken; this run's records go to EXPOUND_DERIVATION, which run.sh then
   appends to the base */
void derivation_open(const char *path) {
  /* places are taken as equal there that a derivation has to prove (stages.c) */
  if (stage_need()) { fprintf(stderr, "EXPOUND_STAGE_NEED: no derivations in such a run\n"); exit(2); }
  im_init(&eqF, 4096); im_init(&tyF, 4096); im_init(&linkF, 4096); im_init(&reflF, 4096); im_init(&infF, 4096);
  im_init(&symF, 4096); im_init(&W->writtenT, 4096); im_init(&W->writtenL, 1024); im_init(&doneDecls, 1024);
  im_init(&pathM, 4096); im_init(&proofT, 4096); im_init(&originM, 4096); im_init(&markM, 4096);
  derivation_on = true;
  const char *base = getenv("EXPOUND_DERIVATION_BASE");
  bool bin = derivationBin(), extends = false;
  setOut(NULL, bin);
  if (base) {
    FILE *probe = fopen(base, "rb");
    if (probe) {
      fclose(probe);
      /* the part appended is in the base's format */
      bin = derivation_is_binary(base); W->cw.bin = bin;
      scan(base); extends = true;
      if (!baseEntry || strcmp(baseEntry, mode_entry()) != 0)
        fatal("derivation: %s has %s for the levels, and this run %s", base, baseEntry ? baseEntry : "no rule", mode_entry());
      printf("derivation: extending %s, %llu declarations done\n", base, (unsigned long long)im_count(&doneDecls));
    }
  }
  W->out = openDerivation(path, bin);   /* text mode: CRLF lines, as Poly/ML writes them */
  if (!W->out) fatal("cannot write the derivation %s", path);
  free(W->path); W->path = xstrdup(path);
  setvbuf(W->out, NULL, _IOFBF, 1 << 20);
  /* the numbers go on from the base's */
  W->rawIds = false; W->tCount = W->tOff > 0 ? W->tOff - 1 : 0; W->fCount = W->fOff > 0 ? W->fOff - 1 : 0;
  if (bin) cw_init_seq(&W->cw, W->out, W->tCount, W->fCount); else cw_init(&W->cw, W->out, false);
  if (!extends) ruleEntry();   /* the base has it already */
}
/* EXPOUND_DERIVATION_DIR: the next module's derivation. Each derivation stands alone: the terms,
   levels and facts the module's records need are written again, though an earlier module of
   the run wrote them; what the checker knows (facts, caches) stays */
/* EXPOUND_DERIVATION_FORGET=1 (with EXPOUND_DERIVATION_DIR): the facts end with the module too (in a run
   over many modules their table is most of the memory), and with them what the checker knows by
   them (caches, classes of convertible terms). A type known from before gets its typing fact
   again where one is asked for (tc.c: tyOf, tyFact, inheritTy). Ported from the stage tree */
static void forgetFacts(void) {
  extern void tc_forget(void);
  tc_forget();
  if (varsInit) { im_clear(&varsM); im_clear(&nodeVarM); }
  clearTemp();
  im_clear(&eqF); im_clear(&tyF); if (subInit) im_clear(&subF); im_clear(&linkF); im_clear(&reflF); im_clear(&symF); im_clear(&infF); if (missInit) im_clear(&missF); if (repairInit) im_clear(&repairM);
  extern void tc_inferForget(void); tc_inferForget();
  im_clear(&pathM); npathE = 0;
}
/* a declaration refused when its derivation is written, as circular or for a step without a reason, is checked once more with no fact
   from before it: one of them can rest on a later theorem, or be the one that no reason was found for */
bool derivation_refused(const char *msg) { return strncmp(msg, "circular: ", 10) == 0 || strncmp(msg, "no reason: ", 11) == 0; }
void derivation_forgetFacts(void) { forgetFacts(); }
static void deferDrop(void); static bool defOn = false;
void derivation_switch(const char *path) {
  if (!derivation_on) { derivation_open(path); return; }
  if (defOn) { wswap = NULL; deferDrop(); }
  { bool part = scopeTrailer(W);
    if (W->out) fclose(W->out);
    partitionClosed(W, part); }
  im_free(&W->writtenT); im_free(&W->writtenL);
  im_init(&W->writtenT, 4096); im_init(&W->writtenL, 1024);
  if (W->structInit) structReset(W);
  if (W->ownInit) ownReset(W);
  if (writtenF) memset(writtenF, 0, capFacts * sizeof(long));
  if (getenv("EXPOUND_DERIVATION_FORGET")) {
    forgetFacts(); nFacts = 0; nBr = 0;
    ffreeAll();
    /* the term-keyed marks (mostly of temporaries, never cleared: most of a long run's maps) */
    im_clear(&markM); im_clear(&proofT); im_clear(&originM);
    /* the module's nodes below the permanent tier: nothing refers to them now (EXPOUND_RECLAIM=0:
       kept, as before) */
    { static int rc = -1; if (rc < 0) { const char *e = getenv("EXPOUND_RECLAIM"); rc = !(e && strcmp(e, "0") == 0); }
      if (rc) { size_t n = term_reclaim(true); if (getenv("EXPOUND_MEMDEBUG")) printf("[mem] %zu nodes freed\n", n); } }
    /* the tables of a module with very many facts are not kept at that size */
    if (capFacts > (1 << 20)) { free(facts); free(hyps); free(writtenF); facts = NULL; hyps = NULL; writtenF = NULL; ATOMIC_SUB(g_derivation_bytes, (size_t)capFacts * (sizeof(Fact) + sizeof(Fvs *) + sizeof(long))); capFacts = 0; }
  }
  W->out = openDerivation(path, derivationBin());
  if (!W->out) fatal("cannot write the derivation %s", path);
  free(W->path); W->path = xstrdup(path);
  setvbuf(W->out, NULL, _IOFBF, 1 << 20);
  setOut(W->out, derivationBin());
  W->rawIds = false; W->tCount = 0; W->fCount = 0;
  if (derivationBin()) cw_init_seq(&W->cw, W->out, 0, 0); else cw_init(&W->cw, W->out, false);
  ruleEntry();
}
/* the node ids started again (term_idsAgain), once everything but the permanent nodes is gone.
   Between modules, with no proof under way. False if the facts are kept over modules */
bool checker_idsAgain(void) {
  const char *e = getenv("EXPOUND_RECLAIM");
  if (e && strcmp(e, "0") == 0) return false;
  if (derivation_on) { if (!getenv("EXPOUND_DERIVATION_FORGET")) return false; derivation_switch("NUL"); }
  else {
    extern void tc_inferForget(void);
    clearEnvCaches(); clearCaches(); tc_inferForget(); tc_declReset();
    term_reclaim(true);
  }
  term_idsAgain();
  return true;
}
void derivation_close(void) {
  if (!W->out) { derivation_partWait(); return; }
  { bool part = scopeTrailer(W);
    fclose(W->out); W->out = NULL; W->cw.f = NULL;
    partitionClosed(W, part); }
  derivation_partWait();
  printf("derivation: %d facts made, %ld written, %ld roots written before, %ld without a reason asked for and %ld written (by all threads), %ld conversions repeated, %ld chains found made, %ld chains through other variables",
         nFacts, written, reused, missing, __atomic_load_n(&g_missingWritten, __ATOMIC_RELAXED), repeated, transReused, dirtyEq);
  if (derivation_skipped > 0) printf(", %ld declarations done before", derivation_skipped);
  printf("\n");
  if (statsOn > 0)
    for (int k = 0; k < nStat; k++) if (statN[k] >= 1000) printf("  facts by rule: %-24s %ld\n", statRule[k], statN[k]);
}

/* ---------------- threads: a worker's derivation, merged by the main thread ---------------- */
/* the main thread's state the workers start from (set by derivation_mergeBegin, before they run) */
static TLS bool wInit = false;
void derivation_workerPhase(MBuf *o, bool shOn, long shLOff, long shTOff) {
  IMap *ms[] = {&eqF, &tyF, &linkF, &reflF, &symF, &infF, &W->writtenT, &W->writtenL, &pathM, &proofT, &originM, &markM};
  if (!wInit) {
    for (int k = 0; k < 12; k++) im_init(ms[k], 4096);
    im_init(&varsM, 4096); im_init(&nodeVarM, 4096); varsInit = true; wInit = true;
  } else {
    for (int k = 0; k < 12; k++) im_clear(ms[k]);
    im_clear(&varsM); im_clear(&nodeVarM);
  }
  npathE = 0; nFacts = 0; nBr = 0; ffreeAll(); if (subInit) im_clear(&subF); if (missInit) im_clear(&missF); if (repairInit) im_clear(&repairM);
  /* a large fact table not kept */
  if (capFacts > (1 << 20)) { free(facts); free(hyps); free(writtenF); facts = NULL; hyps = NULL; writtenF = NULL; size_t b = (size_t)capFacts * (sizeof(Fact) + sizeof(Fvs *) + sizeof(long)); ATOMIC_SUB(g_derivation_bytes, b); g_my_bytes -= (long)b; capFacts = 0; }
  if (writtenF) memset(writtenF, 0, capFacts * sizeof(long));
  derivation_on = shOn; W->lOff = shLOff; W->tOff = shTOff; W->fOff = 0;
  W->out = NULL; cw_reset_rules(&W->cw); cw_initMem(&W->cw, o); W->rawIds = true;
  tc_workerReset();
}
/* a worker's job: its records start a part, which the merge reads alone; its rule codes defined
   in it again (the merge reads a worker's jobs in the module's order, not the order written: a
   code defined in a job read later took the name it had before, in an earlier phase) */
void derivation_jobStart(void) { if (writing() && W->cw.bin) { cw_reset_rules(&W->cw); cw_part(&W->cw); } }

/* the merge: a worker's fact k is numbered wmap[w][k], given as its record is merged (premises
   come first in a worker's records, and its jobs are merged in order); term and level records
   the derivation has already are left W->out, with a term's p or q mark */
void derivation_mergeBegin(bool *shOn, long *shLOff, long *shTOff) {
  *shOn = derivation_on; *shLOff = W->lOff; *shTOff = W->tOff;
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
/* a number, with its sign: long is 32 bits here, so a worker's term past id 2^31 is written negative */
static long rdnum(const char **p) {
  bool neg = **p == '-'; if (neg) (*p)++;
  unsigned long n = 0; while (**p >= '0' && **p <= '9') { n = n * 10 + (unsigned long)(**p - '0'); (*p)++; }
  return (long)(neg ? 0 - n : n);
}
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
/* a worker's term (node id + tOff) by its number in the derivation */
static long mapT(long raw) {
  uint64_t v;
  if (!wtFind((uint64_t)(raw - W->tOff), &v) || v == 0) fatal("merge: term %ld not written", raw);
  return (long)v;
}
/* a quoted string at p: p past it */
static const char *skipQ(const char *p) {
  if (*p != '"') fatal("merge: a declaration line: a name expected");
  for (p++; *p && *p != '"'; p++) if (*p == '\\' && p[1]) p++;
  if (*p == '"') p++;
  return p;
}
static void scopeEnd(void);
static void mergeText(const char *l, size_t n, int w) {
  if (n > 3 && l[0] == '(' && l[1] == 'l' && l[2] == ' ') {
    const char *p = l + 3; long id = rdnum(&p);
    uint64_t key = (uint64_t)(id - W->lOff);
    if ((W->scope && im_find(&W->scL, key, NULL)) || im_find(&W->writtenL, key, NULL)) return;
    if (W->scope) im_insert(&W->scL, key, 1); else im_insert(&W->writtenL, key, 1);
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
    if ((*p >= '0' && *p <= '9') || *p == '-') { long v = rdnum(&p); str_addf(&b, " %ld", mapT(v)); while (*p == ' ') p++; }
    if (*p != '(') fatal("merge: a declaration line: roots expected");
    str_add(&b, " (");
    p++; bool first = true;
    while (*p && *p != ')') {
      if (*p == ' ') { p++; continue; }
      long k = rdnum(&p);
      if (!first) str_add(&b, " ");
      rootNum(&b, wget(w, k)); first = false;
    }
    str_add(&b, p);
    /* the declaration's record after its proof's block: read without the block */
    scopeEnd();
    textRec(&b); str_free(&b);
    return;
  }
  Rec x; memset(&x, 0, sizeof x); x.k = 'x'; x.s = l; x.slen = n; cw_rec(&W->cw, &x);
}
/* the merge's last term record, kept unwritten: it is settled by the record after it, which may
   be its mark (part of its key: a term read as 0 is another node than the same term not read so).
   pendDedup: an equal unmarked term was written (pendNum) */
static void pendKeep(const Rec *m) {
  W->pend = *m;
  if (m->s) {
    if (m->slen + 1 > W->pendScap) { W->pendScap = m->slen + 64; W->pendS = xrealloc(W->pendS, W->pendScap); }
    memcpy(W->pendS, m->s, m->slen); W->pendS[m->slen] = 0; W->pend.s = W->pendS;
  }
  if (m->nls) {
    if (m->nls > W->pendLcap) { W->pendLcap = m->nls + 16; W->pendLs = xrealloc(W->pendLs, W->pendLcap * sizeof(long)); }
    memcpy(W->pendLs, m->ls, m->nls * sizeof(long)); W->pend.ls = W->pendLs;
  }
  W->pendOn = true;
}
/* the kept term written under the next number, its key k1, k2 */
static long pendWrite(uint64_t k1, uint64_t k2) {
  Rec m = W->pend; m.id = ++W->tCount;
  wtUpd((uint64_t)(W->pendRaw - W->tOff), (uint64_t)m.id);
  cw_rec(&W->cw, &m);
  stIns(k1, k2, (uint64_t)m.id);
  return m.id;
}
/* the last term not followed by its mark: unmarked */
static void pendSettle(void) {
  if (!W->pendOn) return;
  W->pendOn = false;
  if (!W->pendDedup) pendWrite(W->pk1, W->pk2);
}
/* the last term followed by its mark */
static void pendMark(char mark) {
  W->pendOn = false;
  if (mark == 'q') {
    /* a proof not read as 0 is of the same node as the unmarked term (a reader takes both the same) */
    if (W->pendDedup) return;
    Rec mk; memset(&mk, 0, sizeof mk); mk.k = mark; mk.id = pendWrite(W->pk1, W->pk2); cw_rec(&W->cw, &mk);
    return;
  }
  uint64_t k1, k2, have;
  recKey(&W->pend, mark, &k1, &k2);
  if (W->pendDedup) W->dedupT--;
  if (stFind(k1, k2, &have)) {
    wtUpd((uint64_t)(W->pendRaw - W->tOff), have); W->dedupT++;
    return;
  }
  Rec mk; memset(&mk, 0, sizeof mk); mk.k = mark; mk.id = pendWrite(k1, k2); cw_rec(&W->cw, &mk);
}
static void mergeRec(Rec *r, int w) {
  bool dd = dedupOn();
  if (dd && !W->structInit) structReset(W);
  if (dd && W->pendOn) {
    if ((r->k == 'p' || r->k == 'q') && r->id == W->pendRaw) { pendMark(r->k); return; }
    pendSettle();
  }
  switch (r->k) {
    case 'x': mergeText(r->s, r->slen, w); return;
    case 't': {
      uint64_t key = (uint64_t)(r->id - W->tOff);
      if (wtFind(key, NULL)) { W->skipped = r->id; return; }
      Rec m = *r;
      switch (r->tk) {
        case K_VAR: m.a = mapT(r->a); if (r->hasB) m.b = mapT(r->b); break;
        case K_APP: case K_LAM: case K_PI: case K_LET: m.a = mapT(r->a); m.b = mapT(r->b); break;
        case K_PROJ: m.a = mapT(r->a); break;
        default: break;
      }
      W->skipped = -1;
      if (dd) {
        uint64_t k1, k2, have;
        recKey(&m, 0, &k1, &k2);
        pendKeep(&m); W->pendRaw = r->id; W->pk1 = k1; W->pk2 = k2;
        if (stFind(k1, k2, &have)) {
          W->pendDedup = true; W->pendNum = (long)have; W->dedupT++;
          wtIns(key, have);
          return;
        }
        /* written once the next record shows whether it is marked */
        W->pendDedup = false;
        return;
      }
      m.id = ++W->tCount;
      wtIns(key, (uint64_t)m.id);
      cw_rec(&W->cw, &m); return;
    }
    case 'p': case 'q': {
      if (r->id == W->skipped) return;
      Rec m = *r; m.id = mapT(r->id); cw_rec(&W->cw, &m); return;
    }
    case 'e': case 'y': {
      W->mNext++;
      long *p = lb(0, r->nls), *a = lb(1, r->naux);
      for (int k = 0; k < r->nls; k++) p[k] = wget(w, r->ls[k]);
      for (int k = 0; k < r->naux; k++) a[k] = mapT(r->aux[k]);
      Rec m = *r; m.ls = p; m.aux = a; m.lhs = mapT(r->lhs); m.rhs = mapT(r->rhs);
      long left;
      if (leaveOut(&m, p, &left)) { wset(w, r->id, left); return; }
      if (dd) {
        uint64_t k1, k2, have;
        recKey(&m, 0, &k1, &k2);
        if (sfFind(k1, k2, &have)) { wset(w, r->id, ruleIs(m.rule, R_TYOF) ? PREM_NONE : (long)have); W->dedupF++; return; }
        long g = ++W->fCount;
        sfIns(k1, k2, (uint64_t)g);
        wset(w, r->id, g); m.id = g;
      } else {
        long g = ++W->fCount; wset(w, r->id, g); m.id = g;
      }
      if (ruleIs(m.rule, R_TYOF)) wset(w, r->id, PREM_NONE);
      ownNote(&m);
      cw_rec(&W->cw, &m); return;
    }
  }
  fatal("merge: a record of kind %c", r->k);
}
/* EXPOUND_SCOPED: the merge of a proof's job begins (the main thread, between derivation_mergeBegin
   and derivation_mergeEnd) */
void derivation_scopeBegin(void) {
  if (!scopedOn() || !W->out || !W->cw.bin || !W->cw.seq || W->scope) return;
  if (!W->scInit) {
    im_init(&W->scT, 4096); im_init(&W->scL, 64); im_init(&W->scOwnT, 4096); im_init(&W->scOwnF, 4096);
    km_init(&W->scST, 4096); km_init(&W->scSF, 4096); W->scInit = true;
  }
  if (dedupOn() && !W->structInit) structReset(W);
  if (!W->ownInit) ownReset(W);
  W->scope = scopedMode() == 1; W->scRec = true;
  W->scOff0 = ftello64(W->out); W->scT0 = W->tCount; W->scF0 = W->fCount; W->scRule0 = cw_nrules(&W->cw);
}
/* its end: at the job's declaration record (which stays outside), or at the job's end */
static void scopeEnd(void) {
  if (!W->scRec) return;
  W->scRec = false;
  pendSettle();
  if (W->nSc == W->capSc) { W->capSc = W->capSc ? 2 * W->capSc : 64; W->sc = xrealloc(W->sc, W->capSc * sizeof *W->sc); }
  struct ScopeEnt *e = &W->sc[W->nSc++];
  e->off0 = W->scOff0; e->off1 = ftello64(W->out); e->t0 = W->scT0; e->t1 = W->tCount; e->f0 = W->scF0; e->f1 = W->fCount;
  if (!W->scope) return;
  W->scope = false;
  im_clear(&W->scT); im_clear(&W->scL); im_clear(&W->scOwnT); im_clear(&W->scOwnF); km_clear(&W->scST); km_clear(&W->scSF);
  /* a rule's code defined in the block: once more for a reader that skips it */
  cw_redefine(&W->cw, W->scRule0);
}
void derivation_scopeEnd(void) { scopeEnd(); }
/* the blocks' table, the derivation's last records: (s off0 off1 t0 t1 f0 f1) each, then
   (sx <offset of the first> <how many>) of a fixed width, so that a reader finds it from the end */
static bool scopeTrailer(Writer *w) {
  if (!w->out || !w->cw.bin || !w->cw.seq || w->nSc == 0) { w->nSc = 0; return false; }
  Writer *sw = wswap; wswap = w;
  scopeEnd();
  long long first = ftello64(w->out);
  for (int i = 0; i < w->nSc; i++) {
    struct ScopeEnt *e = &w->sc[i];
    Str b; str_init(&b);
    str_addf(&b, "(s %lld %lld %ld %ld %ld %ld)", e->off0, e->off1, e->t0, e->t1, e->f0, e->f1);
    textRec(&b); str_free(&b);
  }
  { Str b; str_init(&b); str_addf(&b, "(sx %020lld %010d)", first, w->nSc); textRec(&b); str_free(&b); }
  w->nSc = 0;
  wswap = sw;
  return true;
}
/* EXPOUND_SCOPED=3: a derivation is written to <path>.raw, and rewritten in the kept part and
   blocks (part.c) into <path> on a thread of its own once closed, while the main thread goes on
   with the next module. <path> exists only complete: an older one is removed when the new one is
   begun. EXPOUND_PART_THREADS=<n> (default 2) such threads, at most 2n derivations waiting or
   under way (the main thread waits for room); 0: on the main thread, as before */
static bool rawDerivation(const char *path) { return scopedMode() == 3 && path && strcmp(path, "NUL") != 0; }
static FILE *openDerivation(const char *path, bool bin) {
  if (!rawDerivation(path)) return fopen(path, bin ? "wb" : "w");
  Str raw; str_init(&raw); str_addf(&raw, "%s.raw", path);
  remove(path);
  FILE *f = fopen(raw.s, bin ? "wb" : "w");
  str_free(&raw);
  return f;
}
typedef struct PartJob { char *in, *out; struct PartJob *next; } PartJob;
static SRWLOCK partLk = SRWLOCK_INIT;
static CONDITION_VARIABLE partCv = CONDITION_VARIABLE_INIT;
static PartJob *partHead = NULL, *partTail = NULL;
static int partPending = 0, partThreads = -1;
extern int derivation_partition(const char *in, const char *out);
static DWORD WINAPI partProc(LPVOID arg) {
  (void)arg;
  for (;;) {
    AcquireSRWLockExclusive(&partLk);
    while (!partHead) SleepConditionVariableSRW(&partCv, &partLk, INFINITE, 0);
    PartJob *j = partHead; partHead = j->next; if (!partHead) partTail = NULL;
    ReleaseSRWLockExclusive(&partLk);
    derivation_partition(j->in, j->out);
    free(j->in); free(j->out); free(j);
    AcquireSRWLockExclusive(&partLk);
    partPending--;
    WakeAllConditionVariable(&partCv);
    ReleaseSRWLockExclusive(&partLk);
  }
  return 0;
}
static void partitionClosed(Writer *w, bool blocks) {
  (void)blocks;
  if (!rawDerivation(w->path)) return;
  Str raw; str_init(&raw); str_addf(&raw, "%s.raw", w->path);
  if (partThreads < 0) {
    const char *e = getenv("EXPOUND_PART_THREADS");
    partThreads = e ? atoi(e) : 2; if (partThreads < 0) partThreads = 0;
    for (int k = 0; k < partThreads; k++) {
      HANDLE h = CreateThread(NULL, 1 << 20, partProc, NULL, 0, NULL);
      if (!h) fatal("cannot start a thread for the derivations' partition");
      CloseHandle(h);
    }
  }
  if (partThreads == 0) { derivation_partition(raw.s, w->path); str_free(&raw); return; }
  PartJob *j = xmalloc(sizeof *j); j->in = xstrdup(raw.s); j->out = xstrdup(w->path); j->next = NULL;
  str_free(&raw);
  AcquireSRWLockExclusive(&partLk);
  while (partPending >= 2 * partThreads) SleepConditionVariableSRW(&partCv, &partLk, INFINITE, 0);
  if (partTail) partTail->next = j; else partHead = j;
  partTail = j; partPending++;
  WakeAllConditionVariable(&partCv);
  ReleaseSRWLockExclusive(&partLk);
}
/* every derivation closed so far partitioned and in its place */
void derivation_partWait(void) {
  AcquireSRWLockExclusive(&partLk);
  while (partPending > 0) SleepConditionVariableSRW(&partCv, &partLk, INFINITE, 0);
  ReleaseSRWLockExclusive(&partLk);
}
/* a theorem's statement written before its proof is queued: in no proof's block */
void derivation_keepTerm(Term *t) { if (scopedOn() && derivation_on && writing() && !g_worker) term(t); }
void derivation_mergeRange(FILE *in, long long off0, long long off1, int w) {
  if (!W->out || off1 <= off0) return;
  if (fseeko64(in, off0, SEEK_SET) != 0) fatal("merge: cannot seek");
  /* a worker's file is binary (its ids the checker's), whatever the derivation's format */
  {
    if (w >= nWcr) { wcr = xrealloc(wcr, (w + 1) * sizeof *wcr); for (int q = nWcr; q <= w; q++) wcr[q] = NULL; nWcr = w + 1; }
    if (!wcr[w]) { wcr[w] = xcalloc(1, sizeof(CR)); cr_init(wcr[w], NULL); }
    CR *c = wcr[w];
    cr_seek(c, in, (uint64_t)off0);
    Rec rr;
    while (cr_offset(c) < (uint64_t)off1 && cr_next(c, &rr)) mergeRec(&rr, w);
    pendSettle();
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
void derivation_mergeEnd(void) {
  long taken = W->mNext - W->mStart;
  if (taken <= 0 || wswap) return;   /* a detached derivation: its module's facts are gone */
  if (nBr == capBr) { capBr = capBr ? 2 * capBr : 16; brFrom = xrealloc(brFrom, capBr * sizeof(int)); brCum = xrealloc(brCum, capBr * sizeof(long)); }
  brFrom[nBr] = W->mFrom; brCum[nBr] = (nBr ? brCum[nBr - 1] : 0) + taken; nBr++;
}

/* EXPOUND_OVERLAP: the module's derivation kept for the merge of its proofs, which comes after
   the main thread has gone on to the next modules; the main thread starts a new one (derivation_switch) */
DerivationW *derivation_detach(void) {
  if (!wself.out) return NULL;
  Writer *d = xmalloc(sizeof *d); *d = wself;
  memset(&wself, 0, sizeof wself); wself.lastSkipped = wself.skipped = -1;
  im_init(&wself.writtenT, 4096); im_init(&wself.writtenL, 1024);
  wself.structInit = false; wself.ownInit = false; wself.pendS = NULL; wself.pendScap = 0; wself.pendLs = NULL; wself.pendLcap = 0;
  return d;
}
/* the merge's writer: a detached derivation, or (NULL) the thread's own */
void derivation_mergeInto(DerivationW *w) { wswap = w; }
/* a detached derivation complete: closed and freed */
void derivation_finishDetached(DerivationW *w) {
  if (!w) return;
  { bool part = scopeTrailer(w);
    if (w->out) fclose(w->out);
    partitionClosed(w, part); }
  free(w->path);
  im_free(&w->writtenT); im_free(&w->writtenL);
  if (w->structInit) { km_free(&w->structT); km_free(&w->structF); }
  if (w->ownInit) { im_free(&w->ownT); im_free(&w->ownF); }
  free(w->pendS); free(w->pendLs);
  for (int q = 0; q < w->nW; q++) free(w->wmap[q]);
  free(w->wmap); free(w->wcap); free(w);
}

/* a worker's records in memory, from off0 to off1 */
void derivation_mergeRangeMem(const MBuf *m, long long off0, long long off1, int w) {
  if (!W->out || off1 <= off0) return;
  if (w >= nWcr) { wcr = xrealloc(wcr, (w + 1) * sizeof *wcr); for (int q = nWcr; q <= w; q++) wcr[q] = NULL; nWcr = w + 1; }
  if (!wcr[w]) { wcr[w] = xcalloc(1, sizeof(CR)); cr_init(wcr[w], NULL); }
  CR *c = wcr[w];
  cr_seekMem(c, m, (uint64_t)off0);
  Rec rr;
  while (cr_offset(c) < (uint64_t)off1 && cr_next(c, &rr)) mergeRec(&rr, w);
  pendSettle();
}

/* The main thread's records while proofs are queued. A derivation is in the environment's order
   (a record names only records of the declarations before its own), and a module's proofs are
   checked by the workers as one batch at its end: a declaration the main thread records after
   a queued proof is written as a worker writes (the checker's ids, in memory), a part per
   declaration, and merged in its place among the proofs (derivation_deferMerge). The main thread's
   facts written before are numbered as a worker's meanwhile (their derivation numbers in the
   merge's map), and get their derivation numbers back at the end (derivation_deferFinish) */
#define MAINW MAX_WORKERS
static Writer wdef = {.lastSkipped = -1, .skipped = -1};
static bool defInit = false;
static MBuf defBuf;
static int *segAfter = NULL; static long long *segOff = NULL, *segBody = NULL; static int nSeg = 0, capSeg = 0, segNext = 0;
/* the next declaration's records: a part, merged once the proofs queued before it (after) are */
void derivation_deferSeg(int after) {
  if (!defInit) {
    im_init(&wdef.writtenT, 4096); im_init(&wdef.writtenL, 1024);
    const char *e = getenv("EXPOUND_WORKER_RECORDS_GB");
    mb_init(&defBuf, (size_t)(e && atoi(e) > 0 ? atoi(e) : 64) << 30);
    defInit = true;
  }
  if (!defOn) {
    wswap = NULL;
    for (int i = 0; i <= nFacts && i < capFacts; i++)
      if (writtenF[i]) { long r = fnum(i); wset(MAINW, r, writtenF[i]); writtenF[i] = r; }
    wdef.lOff = wself.lOff; wdef.tOff = wself.tOff; wdef.fOff = wself.fOff; wdef.out = NULL; wdef.rawIds = true;
    cw_reset_rules(&wdef.cw); cw_initMem(&wdef.cw, &defBuf);
    defOn = true; nSeg = 0; segNext = 0;
  }
  wswap = &wdef;
  /* the part before it without a record (a statement only checked): that part taken (a part
     without records is not merged: its reader would go on into the next) */
  if (nSeg > 0 && (long long)defBuf.len == segBody[nSeg - 1]) { segAfter[nSeg - 1] = after; return; }
  if (nSeg == capSeg) {
    capSeg = capSeg ? 2 * capSeg : 256; segAfter = xrealloc(segAfter, capSeg * sizeof(int));
    segOff = xrealloc(segOff, capSeg * sizeof(long long)); segBody = xrealloc(segBody, capSeg * sizeof(long long));
  }
  segAfter[nSeg] = after; segOff[nSeg] = (long long)defBuf.len; nSeg++;
  derivation_jobStart();
  segBody[nSeg - 1] = (long long)defBuf.len;
}
/* the main thread writes the derivation again (the merge) */
void derivation_deferStop(void) { if (wswap == &wdef) wswap = NULL; }
/* the parts that come before proof upto merged (upto < 0: all); inside derivation_mergeBegin/End */
void derivation_deferMerge(int upto) {
  if (!defOn) return;
  while (segNext < nSeg && (upto < 0 || segAfter[segNext] <= upto)) {
    long long a = segOff[segNext], b = segNext + 1 < nSeg ? segOff[segNext + 1] : (long long)defBuf.len;
    segNext++;
    if (b > segBody[segNext - 1]) derivation_mergeRangeMem(&defBuf, a, b, MAINW);
  }
}
static void deferDrop(void) {
  im_clear(&wdef.writtenT); im_clear(&wdef.writtenL); mb_reset(&defBuf);
  defOn = false; nSeg = 0; segNext = 0;
}
void derivation_deferFinish(void) {
  if (!defOn) return;
  wswap = NULL;
  for (int i = 0; i <= nFacts && i < capFacts; i++)
    if (writtenF[i]) writtenF[i] = wget(MAINW, fnum(i));
  deferDrop();
}
