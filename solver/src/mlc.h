/* mlcheck in C: shared declarations. A port of the Standard ML sources in ../ (util.sml,
   config.sml, level.sml, term.sml, cert.sml, tc.sml, inductive.sml, loader.sml, main.sml); the
   comments there describe the algorithms, which are kept one to one. */
#ifndef MLC_H
#define MLC_H

#include <stdint.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <gmp.h>

/* ---------------- exceptions (SML: TypeError, Unknown, Timeout, Subscript, Fail) ---------------- */
enum { EX_TYPE = 1, EX_UNKNOWN, EX_TIMEOUT, EX_SUBSCRIPT, EX_FAIL };
typedef struct Handler { void *jb[5]; struct Handler *prev; size_t smark; } Handler;
extern Handler *g_handler;
extern int g_ex;            /* kind of the exception in flight */
extern char *g_exmsg;       /* its message (TypeError, Fail), malloc'd */
extern int g_exconst;       /* its constant (Unknown) */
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
#ifdef MEMSITES
void *ms_malloc(size_t n, const char *f, int l);
void *ms_calloc(size_t n, size_t m, const char *f, int l);
void *ms_realloc(void *p, size_t n, const char *f, int l);
char *ms_strdup(const char *s, const char *f, int l);
void ms_free(void *p);
void ms_dump(void);
#define xmalloc(n) ms_malloc(n, __FILE__, __LINE__)
#define xcalloc(n, m) ms_calloc(n, m, __FILE__, __LINE__)
#define xrealloc(p, n) ms_realloc(p, n, __FILE__, __LINE__)
#define xstrdup(s) ms_strdup(s, __FILE__, __LINE__)
#define malloc(n) ms_malloc(n, __FILE__, __LINE__)
#define calloc(n, m) ms_calloc(n, m, __FILE__, __LINE__)
#define realloc(p, n) ms_realloc(p, n, __FILE__, __LINE__)
#define free(p) ms_free(p)
#else
void *xmalloc(size_t n);
void *xcalloc(size_t n, size_t m);
void *xrealloc(void *p, size_t n);
char *xstrdup(const char *s);
#endif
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
typedef struct { uint64_t *k; uint64_t *v; uint32_t cap, used; uint64_t cnt; bool scratch; const char *sf; int sl; } IMap;
void (im_init)(IMap *m, uint32_t cap);
#ifdef MEMSITES
#define im_init(m, c) ((m)->sf = __FILE__, (m)->sl = __LINE__, (im_init)(m, c))
#endif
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
  double declTime;
  long tempLimit, envCacheLimit, nodeLimit;
  bool keepTerms;   /* MLCHECK_KEEP_TERMS: clearing the proof tier keeps its terms findable */
  bool verbose, inProof, cheapBeta, instArgsSameFvs, abbrevArgs, inheritTypes, skipProofs;
  int argsRule;            /* 0 table, 1 lean, 2 all */
  int errDepth;
  long certNatUnfold;
  long clears, envClears, retried, retryFail, stackStops, nodeStops, bigNatStops, heapStops;
  long declNodes;
  size_t stackLimit, heapLimit;
} Config;
extern Config cfg;
extern bool g_has_deadline;
extern double g_deadline;
extern uint64_t g_ticks;
extern char *g_stack_base;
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
enum { L_ZERO, L_SUCC, L_MAX, L_IMAX, L_PARAM, L_DUAL };
typedef struct Level { int id; uint8_t kind; bool hp; bool hu; uint8_t fl; struct Level *a, *b; int p; uint32_t size; } Level;   /* hu: an unknown of the relevelling occurs; fl, size: see lv_facts */
typedef struct LevelList { int n; uint32_t hash; Level *l[]; } LevelList;
extern Level *lv_zero;
void level_init(void);
Level *lv_mk(int kind, Level *a, Level *b, int p);
Level *lv_succ(Level *a);
Level *lv_max(Level *a, Level *b);
Level *lv_imax(Level *a, Level *b);
/* relevelling (MLCHECK_RELEVEL): a level may be a pair L_DUAL(a = Lean's level, b = a height expression),
   only at the root. The kernel decides by the Lean part; comparisons log constraints on the heights.
   A level that is not a pair is its own height. */
extern bool rl_on;
static inline Level *lv_lean(Level *l) { return l->kind == L_DUAL ? l->a : l; }
static inline Level *lv_hgt(Level *l) { return l->kind == L_DUAL ? l->b : l; }
Level *lv_dual(Level *lean, Level *h);
Level *lv_pi(Level *a, Level *b);
Level *lv_pi2(Level *a, Level *b, bool dep);
bool rl_stages(void);          /* the sort of a Pi from those of domain and codomain */
bool rl_strict(void);          /* the proved plain-HOL rule is in force for the declaration being solved */
Level *rl_source(Level *l);                /* a level of the source: with a fresh unknown raise */
Level *rl_source_max(Level *l);            /* the same for a parameter used only as Type: the raise stays at zero */
Level *rl_raiseSort(Level *l);             /* strict switch only: let a declared sort rise above its written offset */
Level *rl_raiseField(Level *l);            /* the same for a field/binder sort (MLCHECK_RL_NOFIELDRAISE switches it off) */
bool lv_leq_log(Level *a, Level *b);       /* lv_leq, logging height a <= height b */
bool lv_eq_quiet(Level *a, Level *b);      /* lv_eq on the Lean parts, nothing logged */
void rl_log(int kind, Level *l, Level *r); /* 0: =, 1: <= (heights) */
void rl_begin(void);                       /* forget unknowns and constraints */
int rl_solve(Str *report);                 /* least solution; the number of constraints that fail */
int rl_nunknowns(void);
void rl_dump(void);
void rl_core(const char *who);             /* MLCHECK_RL_UNSATCORE: a smallest clashing set of constraints */
int rl_solve_prefix(long m, Str *report);
int rl_solve_parts(void (*bad)(int owner, const char *msg));   /* a unit in independent parts; the number that fail */
int rl_solve_timed(void (*bad)(int owner, const char *msg), long m, Str *report);   /* one of the three, within the time limit */
extern bool rl_late, rlRelevel;
void rl_moreTime(double s);
extern bool rl_wantBlame;                  /* print the cycle of a unit whose heights grow without bound */
void lv_unknowns(Level *h, void (*f)(int u));
int rl_seed(const int *tu, Level **grp, int ntu, int *out, int max, const int *key, const uint8_t *stored);   /* height polymorphism: seeds for the unknowns of a unit's types */
#define MAX_SEEDS 4096                     /* the most free levels of a declaration; MLCHECK_RL_MAXSEEDS says how many are used, MLCHECK_RL_SEEDSFOR for some declarations */
typedef struct { uint64_t w[MAX_SEEDS / 64]; } SeedSet;
static inline bool ss_has(const SeedSet *s, int k) { return (s->w[k / 64] >> (k % 64)) & 1; }
static inline void ss_add(SeedSet *s, int k) { s->w[k / 64] |= (uint64_t)1 << (k % 64); }
static inline bool ss_join(SeedSet *s, const SeedSet *t) { bool ch = false; for (int i = 0; i < MAX_SEEDS / 64; i++) { uint64_t x = s->w[i] | t->w[i]; if (x != s->w[i]) { s->w[i] = x; ch = true; } } return ch; }   /* true: s has grown */
extern int rl_seedCut;                     /* how many free levels rl_seed left out, as they were over the limit */
void rl_seedMask(int u, const int *seeds, int ns, SeedSet *out);   /* the seeds in the solution of an unknown */
int rl_seedKeep(int *seeds, int ns, bool (*fits)(void));   /* the seeds as rl_seed made them: as many as fit, some merged; how many are left, -1: not even without seeds */
int rl_seedName(int u);
void rl_seedSave(void);                    /* notes the seeds for rl_seedKeep */
int rl_seedRepair(int *seeds, int ns);     /* seeds that do not fit: merges or drops as few as it can; how many are left, -1: no seed is to blame */
void rl_unseed(void);                      /* no seeds, and no solution yet */
Level *rl_fresh(void);                     /* a new unknown (the argument for a seed parameter at a use) */
extern bool g_padConsts;                   /* instLevels: a constant with fewer levels than declared gets the missing parameters */
extern int rl_owner;                       /* the declaration being checked (its constraints are reported under it) */
/* monomorphic mode (MLCHECK_MONO=<instances>): every declaration is run once per closed level instance, under a
   name of its own, without level parameters */
extern bool mono_on;
extern bool mono_large; extern bool mono_elimSym; extern Level *mono_elim; extern const char *mono_recSuffix;   /* the recursor being declared */
int mono_base(int name);        /* the name a monomorphic name was made from; itself otherwise */
int lv_closedNat(Level *l);     /* the value of a closed level, -1 if it has parameters */
extern bool rl_recycle;   /* the unknowns' names are used again in each unit; nodes with unknowns are dropped at its end */
void dropUnknownNodes(void);
long rl_mark(void); void rl_undo(long m);  /* the constraint log: its length, cut back to a length */
extern int rl_site;                        /* the constant whose type was last taken (for the dump) */
int rl_binder_unknown(Level *l);
void rl_mark_unknowns(Level *l, uint8_t *mark);
Level *rl_solved(Level *l);
Level *lv_simp(Level *l);
int rl_arg_unknown(Level *l);
bool rl_try_raise(int x, Level *c, const uint8_t *keep, bool pred);   /* pred: to one below c */
bool rl_try_raise_set(const int *xs, int n, Level *c);
bool rl_seeded(int u);
long rl_nconstraints(void);
static inline Level *lv_param(int p) { return lv_mk(L_PARAM, NULL, NULL, p); }
typedef struct LSubstS { int p; Level *l; } LSubst;
extern const LSubst rl_strip[1];          /* instLevels(rl_strip, 1, t): the Lean part only */
extern const LSubst rl_sentinel[1];       /* instLevels(rl_sentinel, 1, t): the solution applied */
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
typedef struct Fvs { int32_t n; int32_t gen; int32_t v[]; } Fvs;   /* NULL: empty; gen: the arena it lives in */
static inline int fvs_len(const Fvs *f) { return f ? f->n : 0; }
Fvs *fvs_single(int32_t i);
Fvs *fvs_union(Fvs *a, Fvs *b);
Fvs *fvs_remove(int32_t i, Fvs *a);
bool fvs_member(int32_t i, const Fvs *a);
bool fvs_subset(const Fvs *a, const Fvs *b);
bool fvs_equal(const Fvs *a, const Fvs *b);
Fvs *fvs_from(const int32_t *v, int n);   /* sorted, distinct */
Fvs *fvs_copy(const Fvs *a);
extern bool g_fvs_scratch;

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
extern uint64_t g_built, g_found;
extern bool g_can_free;
void term_init(void);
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
uint32_t nodeCounter(void);
void renumberPerm(void);
void clearEnvGen(void);
void dropTypes(void);
extern bool rl_forget; void noteTyped(Term *t); void forgetTyped(void); void tc_unitEnd(void);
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
  int selfName;
  int *lps; int nlps;
  Term *ty;
  int kind;
  /* def */ Term *value; int height;
  /* ind */ int np, ni; int *ctors; int nctors; bool isRec; Level *level;
  /* ctor */ int ind, nf;
  /* rec */ int nmot, nmin; bool k; Rule *rules; int nrules; int recInd;   /* -1: none */
  /* quot */ int quot;
  /* relevelling */ bool bump;     /* stage model, a structure: its level is above a field's because later fields depend on it */
  /* relevelling */ int nseeds;    /* height polymorphism: the last nseeds of lps are seed parameters (no Lean level) */
  /* relevelling */ int rlArity;   /* the leading binders of ty, plus one; 0: not counted */
  /* relevelling */ uint8_t *meets; int nmeets;   /* per leading binder: a type variable that meets a type constructor variable of the signature */
  /* relevelling */ uint8_t *plain;   /* per level parameter of a type former: only in the sorts of its plain type arguments and of its result; NULL: not computed */
  /* relevelling */ uint8_t *cum, *irr, *mono; int nirr, monoState; int cumN, cumArity, cumState;   /* stage model: cumulative level parameters (see cumOf in tc.c) */
  /* relevelling */ uint8_t *sortLike;   /* per level parameter: occurs outside a successor; NULL: not computed */
  int at;   /* parallel run: the number of its module (state.c) */
} CDecl;
CDecl *lookup(int c);
CDecl *declOf(int c);
void addDecl(int c, CDecl *d);
extern IMap tc_classes;
/* state.c: a worker of a parallel run */
extern int g_modAt; extern bool st_on;
void st_begin(int at); void st_module(void); void st_facts(void); void ld_facts(CDecl *d); bool tc_monoTy(CDecl *d); void st_added(int c); void st_ruled(int c);
void st_missed(int c); void st_said(void); extern uint32_t *st_metAt; extern int st_capMet; void st_grow(int at);
static inline void st_met(int at) { if (at >= st_capMet) st_grow(at); st_metAt[at] = (uint32_t)g_modAt; }
void st_write(const char *path); void st_read(const char *path);
void tc_rulesAt(int at);
extern const int abbrevHeight;
void tc_init(void);
void tc_addEqRule(int thm);
extern long eqRuleSteps, eqRuleMisses;
Term *tyOf(Term *t);
Term *whnf(Term *t);
Term *whnfCore(Term *t);
bool defeq(Term *t, Term *s);
bool subtypeT(Term *inferred, Term *expected);
Level *sortOf(Term *t);
bool isProp(Term *t);
bool isProof(Term *t);
Term *inst1(Term *b, Term *v, Term *a);
Term *projType(int s, int i, Term *e);
Term *constType(int c, LevelList *ls);
int tyFact(Term *x);
int subFact(Term *inf, Term *exp);
LSubst *levelSubst(const int *lps, int nlps, LevelList *ls);
void clearCaches(void);
void clearEnvCaches(void);
uint64_t cacheEntries(void);
uint64_t envEntries(void);
void stats_report(void);

/* ---------------- inductive types (ind.c) ---------------- */
void checkRec(const int *block, int nblock, int name, const int *recLps, int nrecLps, Term *ty,
              int np, int ni, int nmot, int nmin, bool k, Rule *rules, int nrules);

/* ---------------- certificates (cert.c) ---------------- */
extern bool cert_on;
typedef struct { int *v; int n, cap; } IVec;
void iv_push(IVec *v, int x);   /* scratch-backed growth */
void cert_open(const char *path);
void cert_close(void);
void cert_switch(const char *path);
bool cert_isDone(const char *name);
extern long cert_skipped;
int cert_refl(Term *t);
int cert_sym(int i);
int cert_miss(const char *rule, Term *a, Term *b);
bool cert_find(Term *a, Term *b, int *out);
int cert_get(Term *a, Term *b);
int cert_trans(const int *l, int n);
void cert_compress(uint32_t x, uint32_t p);
int cert_chain(Term **l, int n);
Fvs *cert_vars(Term *t);
int cert_eq(const char *rule, Term *a, Term *b, const int *prem, int np, Term **aux, int naux, const int *nums, int nnums);
void cert_typing(const char *rule, Term *t, Term *ty, const int *prem, int np);
bool cert_isSub(int i);
int cert_sub(const char *rule, Term *a, Term *b, const int *prem, int np, Term **aux, int naux);   /* a is a subset of b */
void cert_markProof(Term *t);
void cert_levelOrigin(Term *inst, Term *generic);
bool cert_hasOrigin(Term *t);
void cert_typeOf(Term *t);
bool cert_tyKnown(Term *t, int *out);
void cert_via(Term *a, Term *b, Term *a1, Term *b1);
typedef bool (*ParentFn)(uint32_t x, uint32_t *p);
void cert_link(uint32_t a, Term *t, Term *s, ParentFn parentOf);
bool cert_sameClass(Term *t, Term *s, ParentFn parentOf);
void cert_decl(const char *name, const char *kind, const int *lps, int nlps, Term *ty, Term *value, const int *roots, int nroots);

/* ---------------- loader / driver ---------------- */
void load_module(const char *path, const char *modName);
typedef enum { O_OK, O_FAILED, O_TIMEDOUT, O_TRUSTED, O_NOPROOF, O_DEFERRED } OutKind;
typedef struct { char *name; OutKind kind; char *msg; double secs; } Result;
extern Result *g_results; extern int g_nresults, g_capresults;

#endif
