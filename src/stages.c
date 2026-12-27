/* The stage model (EXPOUND_MODE=no-universes and zfc), level parameters that a value does not depend on.

   The stages are cumulative as sets, and for many constants the value of the constant applied to its
   arguments does not depend on the stage chosen for a level parameter (Eq, List, a constructor, a
   recursor, a definition that uses only such places). Such a parameter is cumulative. The analysis below
   finds candidates; what the derivation rests on is a theorem for each constant c so used, named c._stage:

     for all xs, @Eq (T xs) (c.{us} xs) (c.{vs} xs),    vs: max u u' at the cumulative places, u elsewhere,

   the xs up to the last argument whose type depends on such a parameter. It is an ordinary theorem, proved by
   Eq.refl: a definition by unfolding, a structure's constants by their values (rule stageEq). For the types that
   the model has itself (List, Eq, WType, ..) it is an axiom of the export that the Isabelle side proves. An
   equation between c at two instances uses it by the rule thmEq, as the equations of the arithmetic.

   Two runs. EXPOUND_STAGE_NEED=<file>: without derivations; the places are taken as equal where the analysis
   allows it, the constants are collected, their theorems checked at the end (and what these need), and written
   to the file. tools/stage_merge.py puts them into the export, each after its constant. Then the run proper:
   only constants whose theorem has come are compared at different levels. */
#include "expounder.h"

/* a list of names, separated by commas; @file: from that file (the environment does not keep every character) */
static const char *envNames(const char *v) {
  const char *e = mode_env(v); if (!e || *e != '@') return e;
  FILE *f = fopen(e + 1, "rb"); if (!f) { fprintf(stderr, "%s: no file %s\n", v, e + 1); exit(2); }
  fseek(f, 0, SEEK_END); long n = ftell(f); rewind(f);
  char *b = xmalloc(n + 1); n = (long)fread(b, 1, n, f); b[n] = 0; fclose(f);
  while (n > 0 && (b[n - 1] == '\n' || b[n - 1] == '\r')) b[--n] = 0;
  return b;
}
static void cumMark(Level *l, const int *lps, int n, uint8_t *bad) {
  size_t m = smark();
  int *ps = NULL; int k = lv_params(l, &ps);   /* in scratch */
  for (int i = 0; i < k; i++) for (int j = 0; j < n; j++) if (ps[i] == lps[j]) bad[j] = 1;
  srelease(m);
}
static void cumCompute(CDecl *d);
typedef struct { CDecl *self; int selfArity; uint8_t *bad; IMap seen; IMap used; } CumCtx;
static void cumTerm(CumCtx *c, Term *t);
/* EXPOUND_CUM_REL=0: the analysis as it was. On: arguments that the value of an application does not
   depend on are left out (a recursor's motives, those of definitions that only pass them on to such
   places, the arguments of a theorem); and the minor premises of a recursor are functions that are only
   applied, to values that are in the domain at either level, so that a sort as (or at the end of)
   the type of one of their variables does not count */
static bool cumRel(void) { static int on = -1; if (on < 0) { const char *e = getenv("EXPOUND_CUM_REL"); on = !(e && strcmp(e, "0") == 0); } return on; }
static bool cumIrr(CDecl *d, int i) {
  if (!cumRel() || !d) return false;
  if (d->kind == C_THM) return true;
  if (d->kind == C_REC && d->k && (i < d->np + d->nmot || (i >= d->np + d->nmot + d->nmin && i <= d->np + d->nmot + d->nmin + d->ni))) return true;   /* Eq.rec: its minor premise */
  if (d->kind == C_REC) return i >= d->np && i < d->np + d->nmot;
  if (d->kind == C_QUOT) return d->quot == 2 && (i == 2 || i == 4);
  return d->cumState == 2 && d->irr && i < d->nirr && d->irr[i];
}
/* the type of a variable that only takes values of both levels' types: a sort at its end is let through */
static void cumDom(CumCtx *c, Term *t) {
  while (t->kind == K_PI) { cumTerm(c, varTy(t->u.c.a)); t = t->u.c.b; }
  if (t->kind != K_SORT) cumTerm(c, t);
}
static int piLen(Term *t) { int n = 0; while (t->kind == K_PI) { n++; t = t->u.c.b; } return n; }
static void cumMinor(CumCtx *c, Term *t, int n) {
  while (n-- > 0 && t->kind == K_LAM) { cumDom(c, varTy(t->u.c.a)); t = t->u.c.b; }
  cumTerm(c, t);
}
static bool nameIn(const char *q, const char *nm, bool exact);
/* is the constant d, at the levels ls and with nargs arguments, a proof: its type ends in an element of Prop (the
   motive of a match on a proof, a relation). Then it is the one element of a statement, whatever its levels */
static bool endsInProp(Term *t, CDecl *d, LevelList *ls) {
  while (t && t->kind == K_PI) t = t->u.c.b;
  if (!t || t->kind != K_SORT) return false;
  if (lv_isZeroL(t->u.l)) return true;
  if (t->u.l->kind == L_PARAM && d) for (int j = 0; j < d->nlps && j < ls->n; j++) if (d->lps[j] == t->u.l->p) return lv_isZeroL(ls->l[j]);
  return false;
}
static bool isProofOf(CDecl *d, LevelList *ls, int nargs) {
  if (!cumRel() || !d || !d->ty || (d->kind != C_DEF && d->kind != C_REC && d->kind != C_OPQ)) return false;
  Term *t = d->ty; int n = 0;
  while (t->kind == K_PI) { t = t->u.c.b; n++; }
  if (nargs < n) return false;
  while (t->kind == K_APP) t = t->u.c.a;
  if (t->kind == K_VAR) return endsInProp(varTy(t), d, ls);
  if (t->kind == K_CONST) { CDecl *r = lookup(t->x); return r && r->ty && endsInProp(r->ty, r, t->u.ls); }
  return false;
}
static void cumConst(CumCtx *c, Term *h, int nargs) {
  CDecl *d = lookup(h->x); LevelList *ls = h->u.ls;
  for (int j = 0; j < ls->n; j++) {
    bool ok;
    if (!d) ok = false;
    else if (d == c->self) ok = nargs >= c->selfArity;
    else if (d->kind == C_THM) ok = true;   /* a proof: the one element of its statement, with any number of arguments */
    else { cumCompute(d); ok = d->cumState == 2 && nargs >= d->cumPre && (j < d->cumN ? d->cum[j] : d->kind == C_THM); }
    /* EXPOUND_CUMWHY=<names>: which constants make these depend on their levels */
    if (!ok && c->self->selfName >= 0) { const char *e = getenv("EXPOUND_CUMWHY"); if (e && (*e == 42 || nameIn(e, name_str(c->self->selfName), true))) printf("[cum] %s: %s level %d, %d arguments, needs %d\n", name_str(c->self->selfName), name_str(h->x), j, nargs, d ? d->cumArity : -1); }
    if (!ok) cumMark(ls->l[j], c->self->lps, c->self->cumN, c->bad);
  }
}
static void cumTerm(CumCtx *c, Term *t) {
  uint64_t v;
  if (!t || im_find(&c->seen, t->id, &v)) return;
  im_insert(&c->seen, t->id, 1);
  switch (t->kind) {
    case K_SORT: cumMark(t->u.l, c->self->lps, c->self->cumN, c->bad); return;
    case K_LIT: return;
    case K_VAR: im_insert(&c->used, varId(t), 1); return;
    case K_PROJ: cumTerm(c, t->u.pj.e); return;
    case K_CONST: cumConst(c, t, 0); return;
    case K_APP: {
      int n = 0; Term *x = t;
      while (x->kind == K_APP) { n++; x = x->u.c.a; }
      if (x->kind == K_CONST && isProofOf(lookup(x->x), x->u.ls, n)) {   /* only which variables it has */
        uint8_t *was = c->bad, *no = xcalloc(c->self->cumN + 1, 1); IMap seen = c->seen;
        im_init(&c->seen, 64); im_insert(&c->seen, t->id, 1); c->bad = no;
        for (Term *y = t; y->kind == K_APP; y = y->u.c.a) cumTerm(c, y->u.c.b);
        im_free(&c->seen); c->seen = seen; c->bad = was; free(no);
        return;
      }
      if (x->kind == K_CONST) cumConst(c, x, n);
      else if (cumRel() && x->kind == K_LAM) cumMinor(c, x, n);
      else cumTerm(c, x);
      CDecl *hd = x->kind == K_CONST ? lookup(x->x) : NULL;
      if (hd && hd == c->self) hd = NULL;
      Term *mt = NULL; int mlo = 0, mhi = 0;   /* a recursor's minor premises and their types */
      if (cumRel() && hd && hd->kind == C_REC) { mlo = hd->np + hd->nmot; mhi = mlo + hd->nmin; mt = hd->ty; }
      int i = n - 1;
      for (x = t; x->kind == K_APP; x = x->u.c.a, i--) {
        if (cumIrr(hd, i)) continue;
        if (mt && i >= mlo && i < mhi) {
          Term *q = mt; for (int j = 0; j < i && q->kind == K_PI; j++) q = q->u.c.b;
          if (q->kind == K_PI) { cumMinor(c, x->u.c.b, piLen(varTy(q->u.c.a))); continue; }
        }
        cumTerm(c, x->u.c.b);
      }
      return;
    }
    default: {   /* a binder: the type (and the value) of its variable, then the body */
      Term *var = t->u.c.a;
      cumTerm(c, varTy(var)); if (varValOpt(var)) cumTerm(c, varValOpt(var));
      cumTerm(c, t->u.c.b);
      return;
    }
  }
}
/* the number of leading binders (of a Pi or lambda chain, at most max of them) up to the last one whose type
   depends on the stage of a level parameter: an application to that many arguments has a value that does
   not, if the rest does not either */
static int cumPrefix(CDecl *d, int selfArity, Term *t, int kind, int max) {
  int n = d->cumN, last = 0;
  uint8_t *tmp = xcalloc(n ? n : 1, 1);
  for (int i = 0; t && t->kind == kind && i < max; i++, t = t->u.c.b) {
    CumCtx c; c.self = d; c.selfArity = selfArity; c.bad = tmp; im_init(&c.seen, 64); im_init(&c.used, 64);
    cumTerm(&c, varTy(t->u.c.a));
    im_free(&c.seen); im_free(&c.used);
    bool any = false;
    for (int j = 0; j < n; j++) if (tmp[j]) { any = true; tmp[j] = 0; }
    if (any) last = i + 1;
  }
  free(tmp);
  return last;
}
/* is nm, or a name in its namespace (exact: only nm), in the comma-separated list q */
static bool nameIn(const char *q, const char *nm, bool exact) {
  if (!q) return false;
  while (*q) {
    size_t l = strcspn(q, ",");
    if (l && strncmp(nm, q, l) == 0 && (nm[l] == 0 || (!exact && nm[l] == '.'))) return true;
    q += l; if (*q == ',') q++;
  }
  return false;
}
/* EXPOUND_CUM_STAGETY=<names>: types whose sets grow with the stage as the sorts do (Cardinal: with quotient
   representatives of least rank, qmk_stage and quotS_stage in CIC_Quot.thy): a subset where an inferred type
   meets the expected one, different types elsewhere */
static bool stageTy(int c) { static const char *e; static int i = 0; if (!i) { i = 1; e = envNames("EXPOUND_CUM_STAGETY"); } return e && nameIn(e, name_str(c), true); }
/* the values named under such a type (EXPOUND_CUM_STAGEVAL=<prefixes>) that are elements of it when all their
   arguments are there: the same at every stage. Not functions, instances or statements */
static bool stageVal(CDecl *d) {
  /* EXPOUND_CUM_SAME=<names>: single constants with a hand-made proof that they are the same at every stage
     (Module.rank: a supremum of cardinals bounded by the module's) */
  static const char *same; static int j = 0; if (!j) { j = 1; same = envNames("EXPOUND_CUM_SAME"); }
  if (same && d->selfName >= 0 && d->ty && nameIn(same, name_str(d->selfName), true)) return true;
  /* EXPOUND_CUM_NOT=<names>: values that do depend on the stage (Cardinal.univ, Ordinal.univ: the number of all
     ordinals of a stage); the analysis of definitions is right for them */
  static const char *no; static int k = 0; if (!k) { k = 1; no = envNames("EXPOUND_CUM_NOT"); }
  if (no && d->selfName >= 0 && nameIn(no, name_str(d->selfName), true)) return false;
  static const char *e; static int i = 0; if (!i) { i = 1; e = envNames("EXPOUND_CUM_STAGEVAL"); }
  if (!e || d->selfName < 0 || !d->ty || d->kind != C_DEF || !nameIn(e, name_str(d->selfName), false)) return false;
  Term *t = d->ty; while (t->kind == K_PI) t = t->u.c.b;
  while (t->kind == K_APP) t = t->u.c.a;
  /* a relation between such elements, named .._op (ops.py): also the same at every stage */
  if (t->kind == K_SORT && lv_isZeroL(t->u.l)) { const char *nm = name_str(d->selfName); size_t l = strlen(nm); return l > 3 && strcmp(nm + l - 3, "_op") == 0; }
  return t->kind == K_CONST && stageTy(t->x);
}
/* the recursors of the empty types: their theorem is by the recursor itself */
static bool emptyRec(int c) { const char *nm = name_str(c); return strcmp(nm, "False.rec") == 0 || strcmp(nm, "Empty.rec") == 0; }
/* a type looked at before its constructors are there: nothing computed from it is kept */
static TLS bool cumEarly = false;
bool stage_isTy(int c) { return stageTy(c); }
bool stage_isVal(int c) { CDecl *d = lookup(c); return d && stageVal(d); }
static void cumCompute(CDecl *d) {
  if (d->cumState) return;
  d->cumState = 1;

  int n = d->nlps; d->cumN = n;
  uint8_t *bad = xcalloc(n ? n : 1, 1);
  CumCtx c; c.self = d; c.bad = bad; c.selfArity = 0; im_init(&c.seen, 256); im_init(&c.used, 256);
  switch (d->kind) {
    case C_DEF: case C_OPQ: {
      Term *t = d->value;
      d->cumArity = cumPrefix(d, 0, t, K_LAM, 1 << 20);
      int nl = 0;
      while (t && t->kind == K_LAM) { t = t->u.c.b; nl++; }
      if (t) cumTerm(&c, t); else memset(bad, 1, n ? n : 1);
      if (t && cumRel()) {
        d->irr = xmalloc(nl ? nl : 1); d->nirr = nl; int q = 0;
        for (Term *u = d->value; u->kind == K_LAM; u = u->u.c.b, q++) { uint64_t v0; d->irr[q] = !im_find(&c.used, varId(u->u.c.a), &v0); }
      }
      break;
    }
    case C_IND: {
      c.selfArity = d->np + d->ni;
      d->cumArity = d->np + d->ni;   /* provisional, for the occurrences of the type in its own signature */
      d->cumArity = cumPrefix(d, d->np + d->ni, d->ty, K_PI, d->np + d->ni);
      c.selfArity = d->cumArity;
      for (int q = 0; q < d->nctors; q++) {
        CDecl *cd = lookup(d->ctors[q]);
        if (!cd) { cumEarly = true; memset(bad, 1, n ? n : 1); break; }
        /* the constructor has the type's parameters under the same names */
        Term *t = cd->ty;
        if (!t) { cumEarly = true; memset(bad, 1, n ? n : 1); break; }
        for (int k = 0; k < d->np && t->kind == K_PI; k++) t = t->u.c.b;
        for (; t->kind == K_PI; t = t->u.c.b) cumTerm(&c, varTy(t->u.c.a));
        if (cd->nlps != d->nlps) { cumEarly = true; memset(bad, 1, n ? n : 1); break; }
        for (int j = 0; j < n; j++) if (cd->lps[j] != d->lps[j]) bad[j] = 1;
      }
      break;
    }
    default: d->cumArity = d->ty ? cumPrefix(d, 0, d->ty, K_PI, 1 << 20) : 1 << 20; break;
  }
  im_free(&c.seen); im_free(&c.used);
  if (cumEarly) { d->cumState = 0; free(bad); return; }
  d->cum = xmalloc(n ? n : 1);
  for (int j = 0; j < n; j++) d->cum[j] = !bad[j];
  free(bad);
  d->cumState = 2;
  if (stageVal(d)) { memset(d->cum, 1, n ? n : 1); d->cumArity = piLen(d->ty); }
  /* a structure's constants are equal by their values, which take all their arguments; with fewer, from cumPre on (Prod.mk a),
     they are equal functions, compared by eta (stageEta in tc.c) */
  d->cumPre = d->cumArity;
  CDecl *id = d->kind == C_IND ? d : d->kind == C_CTOR ? lookup(d->ind) : d->kind == C_REC && d->recInd >= 0 ? lookup(d->recInd) : NULL;
  if (d->selfName >= 0 && emptyRec(d->selfName)) d->cumArity = 2;
  if (id && id->nctors == 1 && id->ni == 0 && !id->isRec) d->cumArity = d->kind == C_IND ? d->np : d->kind == C_CTOR ? d->np + d->nf : d->np + d->nmot + d->nmin + 1;
  if (d->cumPre > d->cumArity) d->cumPre = d->cumArity;
}

/* ---------------- requests and theorems ---------------- */
bool stage_need(void) { static int m = -1; if (m < 0) m = stagesOn() && getenv("EXPOUND_STAGE_NEED") != NULL; return m; }
/* constants whose analysis is to be made before workers read the environment */
static int *todo = NULL; static int ntodo = 0, captodo = 0;
void stage_added(int c, CDecl *d) {
  if (!stagesOn()) return;
  d->selfName = c;
  if (ntodo == captodo) { captodo = captodo ? 2 * captodo : 1024; todo = xrealloc(todo, captodo * sizeof(int)); }
  todo[ntodo++] = c;
}
static void cumTop(CDecl *d) { cumEarly = false; cumCompute(d); cumEarly = false; }
void stage_flush(void) {
  for (int k = 0; k < ntodo; k++) { CDecl *d = lookup(todo[k]); if (d && d->nlps > 0) { size_t m = smark(); cumTop(d); srelease(m); } }
  ntodo = 0;
}
static CDecl *info(int c) { CDecl *d = lookup(c); if (!d || d->nlps == 0) return NULL; if (d->cumState != 2) { if (g_worker) return NULL; cumTop(d); } return d->cumState == 2 ? d : NULL; }
/* what is wanted: the constants, in the order of the first request */
static IMap wanted; static bool wantedInit = false; static int *wantV = NULL; static int nwant = 0, capwant = 0;
static void want(int c) {
  static char lock = 0; while (__atomic_test_and_set(&lock, __ATOMIC_ACQUIRE)) {}
  {
    if (!wantedInit) { im_init(&wanted, 1024); wantedInit = true; }
    if (!im_find(&wanted, (uint64_t)c, NULL)) {
      im_insert(&wanted, (uint64_t)c, 1);
      if (nwant == capwant) { capwant = capwant ? 2 * capwant : 256; wantV = xrealloc(wantV, capwant * sizeof(int)); }
      wantV[nwant++] = c;
    }
  }
  __atomic_clear(&lock, __ATOMIC_RELEASE);
}
int stage_wanted(int **v) { *v = wantV; return nwant; }
static TLS int curSelf = -1;   /* the constant whose theorem is being checked */
int stage_self(void) { return curSelf; }
void stage_setSelf(int c) { curSelf = c; }
int stage_thmName(int c) { char b[4200]; snprintf(b, sizeof b, "%s._stage", name_str(c)); return name_intern(b); }
int stage_thm(int c) { CDecl *d = lookup(c); return d ? d->stageThm - 1 : -1; }
/* the arguments c's theorem takes: as many as its statement has. An export changed after its theorems were made (proofs moved out
   of definitions) can have theorems for more arguments than the count here */
int stage_arity(int c) { CDecl *d = info(c); return !d ? 0 : d->stageAr ? d->stageAr - 1 : d->cumArity; }
/* c at a and b with n arguments, too few for its theorem but enough for equal functions */
bool stage_partial(int c, int n, LevelList *a, LevelList *b) {
  CDecl *d = stagesOn() ? info(c) : NULL;
  if (!d || (d->kind != C_CTOR && d->kind != C_IND && d->kind != C_REC) || a->n != b->n || n < d->cumPre || n >= d->cumArity) return false;
  for (int i = 0; i < a->n; i++) if (!(i < d->cumN && d->cum[i]) && !lv_eq(a->l[i], b->l[i])) return false;
  return true;
}
bool stage_place(int c, int i) { CDecl *d = info(c); return d && i < d->cumN && d->cum[i]; }
/* every application of t is to an argument of the type it asks for */
static bool appsTyped(IMap *seen, Term *t) {
  if (im_find(seen, t->id, NULL)) return true;
  im_insert(seen, t->id, 1);
  switch (t->kind) {
    case K_APP: {
      if (!appsTyped(seen, t->u.c.a) || !appsTyped(seen, t->u.c.b)) return false;
      Term *w = whnf(tyOf(t->u.c.a));
      return w->kind == K_PI && subtypeT(tyOf(t->u.c.b), varTy(w->u.c.a));
    }
    case K_LAM: case K_PI: return appsTyped(seen, varTy(t->u.c.a)) && appsTyped(seen, t->u.c.b);
    default: return true;
  }
}
/* the run that collects: c's theorem is made and checked at the first request. cast.{u} has none: its proof
   argument is of different types on the two sides; such a constant is compared by its value */
bool stage_check(int c, bool native) {
  int *lps, nlps; Term *v, *t = stage_theorem(c, &lps, &nlps, &v); if (!t) return false;
  int old = curSelf; IMap seen; im_init(&seen, 64);
  curSelf = c;
  bool ok = appsTyped(&seen, t) && (native || (appsTyped(&seen, v) && defeq(t, tyOf(v))));
  curSelf = old; im_free(&seen); return ok;
}
typedef struct { IMap m; uint64_t cuts; int rec; } CycScope; extern void tc_cycOpen(CycScope *c), tc_cycClose(CycScope *c);   /* tc.c */
static bool wantOk(int c, CDecl *d) {
  if (d->stageThm == 0) {
    d->stageThm = -1;   /* under way: a request from below is refused; a stop leaves it so */
    int old = curSelf; Handler h; CycScope cs; tc_cycOpen(&cs);
    if (TRY(h)) { if (stage_check(c, stage_native(c))) { d->stageThm = 1; want(c); } try_pop(&h); tc_cycClose(&cs); }
    else { d->stageThm = 0; curSelf = old; tc_cycClose(&cs); rethrow(); }
    if (d->stageThm == -1) printf("    %s: no theorem for its levels\n", name_str(c));
  }
  return d->stageThm > 0;
}
/* c at the levels a and b, applied to n arguments: equal by its theorem if the arguments are? */
int stage_levels(int c, int n, LevelList *a, LevelList *b) {
  if (!stagesOn() || a->n != b->n) return 0;
  CDecl *d = info(c);
  if (!d || n < d->cumArity || d->kind == C_THM || (d->kind == C_AX && strcmp(name_str(c), "Classical.choice") != 0)) return 0;
  for (int i = 0; i < a->n; i++) if (!(i < d->cumN && d->cum[i]) && !lv_eq(a->l[i], b->l[i])) return 0;
  if (c == curSelf) return d->kind == C_DEF || d->kind == C_OPQ ? 0 : 2;
  if (d->stageAr && !tc_thmReady(d->stageThm - 1)) return 0;
  if (d->stageAr) {   /* its theorem is there: it must fit, else the constant is compared by its value */
    int m = 0; for (int i = 0; i < d->nlps; i++) if (i < d->cumN && d->cum[i]) m++;
    return n >= d->stageAr - 1 && lookup(d->stageThm - 1)->nlps == d->nlps + m;
  }
  if (stage_need()) return wantOk(c, d) ? 1 : 0;
  return d->stageThm ? 1 : 0;
}
void stage_setThm(int c, int thm) { CDecl *d = lookup(c); if (d) { d->stageThm = thm + 1; d->stageAr = piLen(lookup(thm)->ty) + 1; } }
/* the theorem for c: its level parameters (those of c, then a new one for each cumulative place), its
   statement and proof. NULL: no such place */
Term *stage_theorem(int c, int **lps, int *nlps, Term **value) {
  CDecl *d = info(c); if (!d) return NULL;
  int n = d->nlps, m = 0; for (int i = 0; i < n; i++) if (d->cum[i]) m++;
  if (m == 0) return NULL;
  int *ps = palloc((n + m) * sizeof(int)); int k = n;
  Level **u = salloc(n * sizeof(Level *)), **v = salloc(n * sizeof(Level *));
  for (int i = 0; i < n; i++) ps[i] = d->lps[i];
  for (int i = 0; i < n; i++) {
    u[i] = v[i] = lv_param(ps[i]);
    if (!d->cum[i]) continue;
    char b[256];
    for (int q = 0; ; q++) {
      if (q == 0) snprintf(b, sizeof b, "%.200s_s", name_str(ps[i])); else snprintf(b, sizeof b, "%.200s_s%d", name_str(ps[i]), q);
      int nm = name_intern(b); bool used = false; for (int j = 0; j < k; j++) used = used || ps[j] == nm;
      if (!used) { ps[k] = nm; break; }
    }
    v[i] = lv_max(u[i], lv_param(ps[k])); k++;
  }
  Term *l = mkConst(c, ll_intern(u, n)), *r = mkConst(c, ll_intern(v, n));
  /* T: r's type from c's own. The one noted at r can have come from a reduction and name constants that are not there yet
     where the theorem goes (WithZero for Option) */
  Term *t = d->ty, *T = constType(c, r->u.ls); int a = d->cumArity; Term **xs = salloc((a ? a : 1) * sizeof(Term *));
  for (int i = 0; i < a; i++) {
    if (t->kind != K_PI) t = whnf(t);
    if (t->kind != K_PI) return NULL;
    xs[i] = t->u.c.a; l = mkApp(l, xs[i]); r = mkApp(r, xs[i]); t = t->u.c.b;
    if (T->kind != K_PI) T = whnf(T);
    if (T->kind != K_PI) return NULL;
    T = inst1(T->u.c.b, T->u.c.a, xs[i]);
  }
  Level *w = sortOf(tyOf(T));
  LevelList *wl = ll_intern(&w, 1);
  Term *s = mkApp(mkApp(mkApp(mkConst(name_intern("Eq"), wl), T), l), r);
  Term *p = mkApp(mkApp(mkConst(name_intern("Eq.refl"), wl), T), r);
  if (emptyRec(c) && a == 2 && n == 1) {
    Level *z = lv_zero;
    p = mkApp(mkApp(mkConst(c, ll_intern(&z, 1)), mkLam(xs[1], s)), xs[1]);
  }
  for (int i = a - 1; i >= 0; i--) { s = mkPi(xs[i], s); p = mkLam(xs[i], p); }
  *lps = ps; *nlps = n + m; *value = p;
  return s;
}
