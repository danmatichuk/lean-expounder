/* The expounder: shared declarations. A port of the original mlcheck in Standard ML (in this repository's first commits: util.sml,
   config.sml, level.sml, term.sml, cert.sml, tc.sml, inductive.sml, loader.sml, main.sml); the
   comments there describe the algorithms, which are kept one to one. */
#ifndef EXPOUNDER_H
#define EXPOUNDER_H

#include <stdint.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <gmp.h>
#include "mode.h"

/* threads (EXPOUND_THREADS, par.c): the proofs of a module's theorems checked by workers at its
   end, the environment then read-only. What a check builds and caches is the thread's own */
#define TLS __thread
extern TLS bool g_worker;         /* this thread is a worker */
extern TLS long g_my_bytes;       /* this thread's maps, facts and variable sets, in bytes */
void tc_declReset(void);           /* tc.c: per-declaration modes back to their defaults */
size_t heap_used(void);           /* the bytes counted as in use, all threads */
#define MAX_WORKERS 256
extern volatile size_t g_wBytes[MAX_WORKERS]; /* each worker's own bytes, published at its ticks; 0 when idle */
size_t worker_bytes(void);        /* this worker's own: g_my_bytes and its nodes since its last reclaim */
#define ATOMIC_ADD(x, n) __atomic_fetch_add(&(x), (n), __ATOMIC_RELAXED)
#define ATOMIC_SUB(x, n) __atomic_fetch_sub(&(x), (n), __ATOMIC_RELAXED)

/* ---------------- exceptions (SML: TypeError, Unknown, Timeout, Subscript, Fail) ---------------- */
enum { EX_TYPE = 1, EX_UNKNOWN, EX_TIMEOUT, EX_SUBSCRIPT, EX_FAIL };
typedef struct Handler { void *jb[5]; struct Handler *prev; size_t smark; int cyc; } Handler;
extern TLS Handler *g_handler;
extern TLS int g_ex;            /* kind of the exception in flight */
extern TLS char *g_exmsg;       /* its message (TypeError, Fail), malloc'd */
extern TLS int g_exconst;       /* its constant (Unknown) */
void try_push(Handler *h);
void try_pop(Handler *h);
#define TRY(h) (try_push(&(h)), __builtin_setjmp((h).jb) == 0)
_Noreturn void throw_ex(int kind);
_Noreturn void rethrow(void);
_Noreturn void err(const char *msg);
_Noreturn void errf(const char *fmt, ...);
_Noreturn void raise_unknown(int c);
_Noreturn void raise_timeout(void);
_Noreturn void raise_subscript(void);
_Noreturn void raise_type(const char *msg);
_Noreturn void raise_fail(const char *msg);
_Noreturn void fatal(const char *fmt, ...);

/* ---------------- memory ---------------- */
/* scratch: a LIFO arena for what a call allocates and drops on return (SML lists, memo tables);
   a handler restores its mark */
void *salloc(size_t n);
size_t smark(void);
void srelease(size_t m);
/* permanent: never freed */
void *palloc(size_t n);
void *xmalloc(size_t n);
void *xcalloc(size_t n, size_t m);
void *xrealloc(void *p, size_t n);
char *xstrdup(const char *s);
extern size_t g_palloc_bytes;

/* growable string */
typedef struct { char *s; size_t n, cap; } Str;
void str_init(Str *b);
void str_add(Str *b, const char *s);
void str_addn(Str *b, const char *s, size_t n);
void str_addf(Str *b, const char *fmt, ...);
void str_free(Str *b);

/* ---------------- hash maps ---------------- */
/* integer keys (as IHT): insert overwrites (SML: shadows; find returns the newest) and counts,
   update replaces */
typedef struct { uint64_t *k; uint64_t *v; uint32_t cap, used; uint64_t cnt; bool scratch, shared; } IMap;
/* EXPOUND_OVERLAP: the main thread goes on with the next modules while workers check proofs. A
   table the workers read (shared) is then grown or freed only while they are paused */
extern bool g_overlap;
bool ov_pause(void);                 /* the workers paused if they may be reading (main thread, overlap) */
void ov_resume(bool paused);
void im_share(IMap *m);
void im_init(IMap *m, uint32_t cap);
void im_init_s(IMap *m, uint32_t cap);   /* in the scratch arena */
bool im_find(const IMap *m, uint64_t key, uint64_t *val);
void im_insert(IMap *m, uint64_t key, uint64_t val);
void im_update(IMap *m, uint64_t key, uint64_t val);
void im_clear(IMap *m);
void im_free(IMap *m);
static inline uint64_t im_count(const IMap *m) { return m->cnt; }
/* two-word keys */
typedef struct { uint64_t *k; uint64_t *v; uint32_t cap, used; uint64_t cnt; } KMap;
void km_init(KMap *m, uint32_t cap);
bool km_find(const KMap *m, uint64_t k1, uint64_t k2, uint64_t *val);
void km_insert(KMap *m, uint64_t k1, uint64_t k2, uint64_t val);
void km_clear(KMap *m);
void km_free(KMap *m);
static inline uint64_t mix64(uint64_t x) {
  x ^= x >> 30; x *= 0xbf58476d1ce4e5b9ULL; x ^= x >> 27; x *= 0x94d049bb133111ebULL; x ^= x >> 31; return x;
}
static inline uint64_t pair_key(uint64_t a, uint64_t b) { return (a << 32) | (b & 0xffffffffULL); }

/* ---------------- names ---------------- */
int name_intern(const char *s);
int name_intern_n(const char *s, size_t n);
const char *name_str(int i);

/* ---------------- config ---------------- */
typedef struct {
  double declTime, againTime;
  long tempLimit, envCacheLimit, nodeLimit, workerNodeLimit, againNodeLimit;
  size_t workerResetBytes, heapGate;
  bool keepTerms;   /* EXPOUND_KEEP_TERMS: clearing the proof tier keeps its terms findable */
  bool verbose, inProof, cheapBeta, instArgsSameFvs, abbrevArgs, inheritTypes, skipProofs;
  int argsRule;            /* 0 table, 1 lean, 2 all, 3 near */
  int errDepth;
  long derivationNatUnfold;
  long clears, envClears, retried, retryFail, stackStops, nodeStops, bigNatStops, heapStops;
  long declNodes;
  size_t stackLimit, heapLimit;
} Config;
extern TLS Config cfg;
extern Config *g_mainCfg;
extern TLS bool g_has_deadline;
extern TLS double g_deadline;
extern TLS uint64_t g_ticks;
extern TLS char *g_stack_base;
double now_sec(void);
void tick_check(void);
static inline void tick(void) {
  g_ticks++;
  if ((size_t)(g_stack_base - (char *)__builtin_frame_address(0)) > cfg.stackLimit && g_has_deadline) {
    cfg.stackStops++; raise_timeout();
  }
  if ((g_ticks & 4095) == 0) tick_check();
}

/* ---------------- levels ---------------- */
enum { L_ZERO, L_SUCC, L_MAX, L_IMAX, L_PARAM };
typedef struct Level { int id; uint8_t kind; bool hp; struct Level *a, *b; int p; } Level;
typedef struct LevelList { int n; uint32_t hash; Level *l[]; } LevelList;
extern Level *lv_zero;
void level_init(void);
Level *lv_mk(int kind, Level *a, Level *b, int p);
static inline Level *lv_succ(Level *a) { return lv_mk(L_SUCC, a, NULL, 0); }
static inline Level *lv_max(Level *a, Level *b) { return lv_mk(L_MAX, a, b, 0); }
static inline Level *lv_imax(Level *a, Level *b) { return lv_mk(L_IMAX, a, b, 0); }
static inline Level *lv_param(int p) { return lv_mk(L_PARAM, NULL, NULL, p); }
typedef struct { int p; Level *l; } LSubst;
Level *lv_inst(const LSubst *s, int n, Level *l);
bool lv_isZero(Level *l);
bool lv_leq(Level *a, Level *b);
bool lv_eq(Level *a, Level *b);
bool lv_isZeroL(Level *l);
void lv_toString(Str *b, Level *l);
int lv_params(Level *l, int **out);   /* scratch */
LevelList *ll_intern(Level **ls, int n);
extern LevelList *ll_empty;

/* ---------------- variable sets (sorted ids) ---------------- */
typedef struct Fvs { int32_t n; int32_t v[]; } Fvs;   /* NULL: empty */
static inline int fvs_len(const Fvs *f) { return f ? f->n : 0; }
Fvs *fvs_single(int32_t i);
Fvs *fvs_union(Fvs *a, Fvs *b);
Fvs *fvs_remove(int32_t i, Fvs *a);
bool fvs_member(int32_t i, const Fvs *a);
bool fvs_subset(const Fvs *a, const Fvs *b);
bool fvs_equal(const Fvs *a, const Fvs *b);
Fvs *fvs_from(const int32_t *v, int n);   /* sorted, distinct */
Fvs *fvs_copy(const Fvs *a);
extern TLS bool g_fvs_scratch;

/* ---------------- terms ---------------- */
enum { K_SORT, K_CONST, K_VAR, K_APP, K_LAM, K_PI, K_LET, K_LIT, K_PROJ };
typedef struct Term Term;
struct Term {
  uint32_t id, hash;
  uint8_t kind, gen, lp, pad;
  int32_t x;            /* var id, proj field, const name */
  Term *ty;             /* the type slot */
  Fvs *fvs;
  union {
    struct { Term *a, *b; } c;           /* app f a, binders v b, var ty val */
    struct { Term *e; int32_t s; } pj;   /* proj: structure name s, field x */
    Level *l;                            /* sort */
    LevelList *ls;                       /* const */
    __mpz_struct n[1];                   /* lit */
  } u;
};
#define T_KIND(t) ((t)->kind)
static inline uint32_t tid(const Term *t) { return t->id; }
static inline bool isPerm(const Term *t) { return t->gen == 2; }
static inline bool isEnv(const Term *t) { return t->gen >= 1; }
static inline int32_t varId(const Term *v) { return v->x; }
static inline Term *varTy(const Term *v) { return v->u.c.a; }
static inline Term *varValOpt(const Term *v) { return v->u.c.b; }
Term *varVal(Term *v);
extern TLS uint64_t g_built, g_found;
extern bool g_can_free;
void term_init(void);
void term_threadInit(void);
double term_idsUsed(void);
void term_idsAgain(void);
size_t term_reclaim(bool withEnv);   /* a worker's own temporary table */
Term *mkSort(Level *l);
Term *mkConst(int c, LevelList *ls);
Term *mkConstL(int c, Level **ls, int n);
Term *mkVar(int32_t i, Term *ty, Term *val);
Term *mkApp(Term *f, Term *a);
Term *mkLam(Term *v, Term *b);
Term *mkPi(Term *v, Term *b);
Term *mkLet(Term *v, Term *b);
Term *mkLit(const mpz_t n);
Term *mkLitUi(unsigned long n);
Term *mkProj(int s, int i, Term *e);
Term *mkApps(Term *f, Term **args, int n);
Term *lookupApp(Term *f, Term *a);        /* existing nodes only (checked constructors) */
Term *lookupVar(int32_t i, Term *ty, Term *val);
Term *lookupPi(Term *v, Term *b);
Term *lookupProj(int s, int i, Term *e);
int children(Term *t, Term *out[2]);
typedef struct { Term *h; Term **args; int n; } Spine;
Spine spine(Term *t);         /* args in scratch */
Term *headOf(Term *t);
void promote(Term *t);
void promoteEnv(Term *t);
void clearTemp(void);
void clearEnvGen(void);
uint64_t envGenCount(void);
uint64_t tempCount(void);
uint64_t permCount(void);
int32_t freshId(void);
typedef struct { int32_t i; Term *t; } SigmaE;
Term *substMany(const SigmaE *sig, int n, Term *t);
Term *instLevels(const LSubst *s, int n, Term *t);
void term_toString(Str *b, int depth, Term *t);
char *term_str(int depth, Term *t);   /* malloc'd */
void reclaim(void);
size_t term_bytes(void);

/* ---------------- environment and checker (tc.c) ---------------- */
enum { C_AX, C_DEF, C_THM, C_OPQ, C_IND, C_CTOR, C_REC, C_QUOT };
typedef struct { int ctor, nf; Term *rhs; } Rule;
typedef struct CDecl {
  int *lps; int nlps;
  Term *ty;
  int kind;
  /* def */ Term *value; int height;
  /* ind */ int np, ni; int *ctors; int nctors; bool isRec; Level *level;
  /* ctor */ int ind, nf;
  /* rec */ int nmot, nmin; bool k; Rule *rules; int nrules; int recInd;   /* -1: none */
  /* quot */ int quot;
  /* the order in which the statements came into the environment (the replay takes declarations
     in it: a theorem's proof is checked later, by a worker, but its statement came first) */
  long seq;
  /* stages.c: the analysis of level parameters that the value does not depend on; the theorem + 1 */
  int selfName, cumState, cumN, cumArity, cumPre, nirr, stageThm, stageAr; uint8_t *cum, *irr;
} CDecl;
bool stage_need(void);
void stage_added(int c, CDecl *d);
void stage_flush(void);
bool stage_isTy(int c); bool stage_isVal(int c);
void stage_finish(void);
bool stage_check(int c, bool native); bool stage_native(int c);
int stage_wanted(int **v);
int stage_self(void);
extern TLS long tc_proofSeq; bool tc_thmReady(int c); int tc_natOpSeq(int c, int *thm);
void stage_setSelf(int c);
int stage_thmName(int c);
int stage_thm(int c);
int stage_arity(int c);
bool stage_partial(int c, int n, LevelList *a, LevelList *b);
bool stage_place(int c, int i);
bool stageVia(Term *a, Term *b);
int stage_levels(int c, int n, LevelList *a, LevelList *b);
void stage_setThm(int c, int thm);
Term *stage_theorem(int c, int **lps, int *nlps, Term **value);
int constArgFacts(Term *c, Term **args, int n, int **facts);
CDecl *lookup(int c);
long declSeqNext(void);
CDecl *declOf(int c);
void addDecl(int c, CDecl *d);
extern IMap tc_classes;
extern const int abbrevHeight;
void tc_init(void);
void tc_addEqRule(int thm);
extern TLS long eqRuleSteps, eqRuleMisses;
Term *tyOf(Term *t);
Term *whnf(Term *t);
Term *whnfCore(Term *t);
bool defeq(Term *t, Term *s);
Level *sortOf(Term *t);
bool isProp(Term *t);
bool isProof(Term *t);
Term *inst1(Term *b, Term *v, Term *a);
Term *projType(int s, int i, Term *e);
Term *constType(int c, LevelList *ls);
int tyFact(Term *x);
extern TLS int g_noInfer;
LSubst *levelSubst(const int *lps, int nlps, LevelList *ls);
void clearCaches(void);
void clearEnvCaches(void);
uint64_t cacheEntries(void);
uint64_t envEntries(void);
void stats_report(void);

/* ---------------- inductive types (ind.c) ---------------- */
void checkRec(const int *block, int nblock, int name, const int *recLps, int nrecLps, Term *ty,
              int np, int ni, int nmot, int nmin, bool k, Rule *rules, int nrules);

/* ---------------- derivations (derivation.c) ---------------- */
extern TLS bool derivation_on;
typedef struct { int *v; int n, cap; } IVec;
void iv_push(IVec *v, int x);   /* scratch-backed growth */
void derivation_open(const char *path);
void derivation_close(void);
void derivation_partWait(void);   /* the derivations closed so far partitioned (EXPOUND_SCOPED=3) */
void derivation_switch(const char *path);
bool derivation_isDone(const char *name);
void derivation_forgetFacts(void);
bool derivation_refused(const char *msg);
extern long derivation_skipped;
int derivation_refl(Term *t);
int derivation_sym(int i);
int derivation_miss(const char *rule, Term *a, Term *b);
int derivation_sub(const char *rule, Term *a, Term *b, const int *prem, int np, Term **aux, int naux);
bool derivation_findSub(Term *a, Term *b, int *res);
/* the stage model (EXPOUND_MODE=no-universes and zfc): universes are sets, larger ones containing the smaller; tc.c */
bool stagesOn(void);
bool strictOn(void);
bool subtypeT(Term *inf, Term *exp);
int subFact(Term *inf, Term *exp);
bool tc_occurs(Term *v, Term *t);
bool derivation_find(Term *a, Term *b, int *out);
int derivation_get(Term *a, Term *b);
int derivation_trans(const int *l, int n);
void derivation_compress(uint32_t x, uint32_t p);
int derivation_chain(Term **l, int n);
Fvs *derivation_vars(Term *t);
int derivation_eq(const char *rule, Term *a, Term *b, const int *prem, int np, Term **aux, int naux, const int *nums, int nnums);
void derivation_typing(const char *rule, Term *t, Term *ty, const int *prem, int np);
Term *derivation_tyOfFact(int i);
bool derivation_isConv(int i);
bool derivation_isSub(int i);
int subFactUp(Term *inf, Term *exp);
int derivation_infer(Term *t, Term *ty, const int *prem, int np);
bool derivation_inferKnown(Term *t, int *i);
int derivation_tyOfHint(Term *t, Term *ty);
bool derivation_isZeroProof(Term *t);
void derivation_markProof(Term *t);
void derivation_levelOrigin(Term *inst, Term *generic);
bool derivation_hasOrigin(Term *t);
void derivation_typeOf(Term *t);
bool derivation_tyKnown(Term *t, int *out);
void derivation_tySet(Term *t, int i);
void derivation_scopeBegin(void);
void derivation_scopeEnd(void);
void derivation_keepTerm(Term *t);
void derivation_via(Term *a, Term *b, Term *a1, Term *b1);
typedef bool (*ParentFn)(uint32_t x, uint32_t *p);
void derivation_link(uint32_t a, Term *t, Term *s, ParentFn parentOf);
bool derivation_sameClass(Term *t, Term *s, ParentFn parentOf);
bool derivation_known(Term *t, Term *s);
void derivation_decl(const char *name, const char *kind, const int *lps, int nlps, Term *ty, Term *value, const int *roots, int nroots);
void derivation_struct(const char *name, const CDecl *d);

/* ---------------- loader / driver ---------------- */
void load_module(const char *path, const char *modName);
typedef enum { O_OK, O_FAILED, O_TIMEDOUT, O_TRUSTED, O_NOPROOF, O_DEFERRED, O_QUEUED } OutKind;
typedef struct { char *name; OutKind kind; char *msg; double secs; } Result;
extern Result *g_results; extern int g_nresults, g_capresults;

/* threads (par.c, and the parts of each file a worker needs) */
int par_threads(void);                       /* EXPOUND_THREADS: workers, 0 or 1 for none */
typedef void (*ParJobFn)(int job);
void par_run(int njobs, ParJobFn fn, void (*done)(int job));   /* done(k) on the main thread, k in order */
void par_runAlone(int njobs, ParJobFn fn, void (*done)(int job));   /* each job with no other beside it */
typedef struct ParBatch ParBatch;
typedef void (*ParBatchFn)(ParBatch *b, int job);
typedef void (*ParDoneFn)(ParBatch *b, int job);
ParBatch *par_submit(int n, ParBatchFn fn, ParDoneFn done, void *ctx, bool alone);
void *par_ctx(ParBatch *b);
long par_batchId(ParBatch *b);
bool par_isFirst(ParBatch *b);               /* every batch submitted before b merged and freed */
bool par_pollBatch(ParBatch *b);             /* done(b, k) for the jobs finished, in order; true: all merged */
void par_waitBatch(ParBatch *b);
void par_freeBatch(ParBatch *b);
void par_pause(void);                        /* no job running or started until par_resume */
void par_resume(void);
bool par_active(void);                       /* jobs queued or running */
extern volatile long g_parDoneCount;
extern long g_parPauses;
typedef void (*ModFinish)(void *arg);
bool overlap_poll(void);                     /* EXPOUND_OVERLAP: the modules whose proofs are done, ended */
void overlap_waitHeap(size_t limit);          /* modules finished, oldest first, until the heap is under limit */
extern long g_ovHeapWaits;
void overlap_wait(int maxLeft);              /* until at most maxLeft modules wait for their proofs */
void overlap_moduleEnd(ModFinish finish, void *arg);   /* main.c: the module's end, done in order */
int par_worker(void);                        /* this worker's number (0 on the main thread) */
void name_reserve(int n);
void level_threadInit(void);
void tc_threadInit(void);
void tc_workerReset(void);
void tc_mainPrepare(void);
void derivation_jobStart(void);                   /* a worker's job: its records a part of their own */
struct MBuf_;
void derivation_workerPhase(struct MBuf_ *o, bool shOn, long shLOff, long shTOff);   /* a worker: fresh facts, its records to o */
void derivation_mergeBegin(bool *shOn, long *shLOff, long *shTOff);   /* what the workers start from */
typedef struct Writer DerivationW;
DerivationW *derivation_detach(void);                    /* EXPOUND_OVERLAP: the module's derivation kept for its merge */
void derivation_mergeInto(DerivationW *w);               /* the merge writes to w (NULL: the thread's own) */
void derivation_finishDetached(DerivationW *w);
void derivation_mergeRange(FILE *in, long long off0, long long off1, int worker);
void derivation_mergeRangeMem(const struct MBuf_ *m, long long off0, long long off1, int worker);
void derivation_deferSeg(int after); void derivation_deferStop(void); void derivation_deferMerge(int upto); void derivation_deferFinish(void);
extern size_t g_mbuf_bytes;
void derivation_mergeEnd(void);

#endif
