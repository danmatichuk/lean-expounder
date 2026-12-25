/* The state of a module: its declarations as they are in the environment once it is done (solved heights, proofs
   left out), for the other workers of a parallel run (scripts/parallel.py). A worker that has loaded the states of
   all modules a module uses goes on as if it had solved them itself. Terms are written node by node, with the ids
   of their variables, and come back as the same nodes without any check. For the programs of one run only: the file has no
   version and the byte order of the machine. */
#include "mlc.h"

int g_modAt = 0;                 /* the number of the current module in the whole list; 0: no parallel run */
bool st_on = false;
static int *added = NULL; static int nadded = 0, capadded = 0;   /* the names declared by the current module, in order */
static int *ruled = NULL; static int nruled = 0, capruled = 0;   /* its equations that are rules (tc_addEqRule) */
static void push(int **v, int *n, int *cap, int x) { if (*n == *cap) { *cap = *cap ? 2 * *cap : 256; *v = xrealloc(*v, *cap * sizeof(int)); } (*v)[(*n)++] = x; }
void st_added(int c) { push(&added, &nadded, &capadded, c); }
void st_module(void) { nadded = 0; }   /* a module begins */
/* What is found out about types that name each other can depend on which one is asked first: at the end of their module, always in its order */
void st_facts(void) { for (int k = 0; k < nadded; k++) { CDecl *d = lookup(added[k]); if (d && (d->kind == C_IND || d->kind == C_REC)) { tc_monoTy(d); ld_facts(d); } } }
void st_ruled(int c) { if (st_on) push(&ruled, &nruled, &capruled, c); }
/* What the current module really asked for: the modules whose declarations it found, and the names that it did not find. parallel.py compares
   both with what it knows of the uses: a module that it did not load, or loaded by chance, is an error of the round, not of a declaration */
uint32_t *st_metAt = NULL; int st_capMet = 0;       /* module -> the last one that met it */
static uint32_t *missAt = NULL; static int capMiss = 0; static int *miss = NULL; static int nmiss = 0, capmiss = 0;
void st_grow(int at) { int n = 2 * at + 1024; st_metAt = xrealloc(st_metAt, n * sizeof *st_metAt); memset(st_metAt + st_capMet, 0, (n - st_capMet) * sizeof *st_metAt); st_capMet = n; }
void st_missed(int c) {
  if (c < 0) return;
  if (c >= capMiss) { int n = 2 * c + 1024; missAt = xrealloc(missAt, n * sizeof *missAt); memset(missAt + capMiss, 0, (n - capMiss) * sizeof *missAt); capMiss = n; }
  if (missAt[c] != (uint32_t)g_modAt) { missAt[c] = (uint32_t)g_modAt; push(&miss, &nmiss, &capmiss, c); }
}
/* on the output, after the module: what it asked for, and the names that it declared */
void st_said(void) {
  st_on = false; printf("@@met"); for (int k = 1; k < st_capMet; k++) if (st_metAt[k] == (uint32_t)g_modAt && k != g_modAt) printf("\t%d", k);
  printf("\n"); for (int k = 0; k < nmiss; k++) if (!lookup(miss[k])) printf("@@miss\t%s\n", name_str(miss[k]));
  for (int k = 0; k < nadded; k++) printf("@@decl\t%s\n", name_str(added[k]));
  nmiss = 0;
}
void st_begin(int at) { st_on = true; g_modAt = at; nadded = nruled = 0; tc_rulesAt(at); }

/* ---- writing ---- */
typedef struct { int32_t *v; size_t n, cap; } Buf;
static Buf bl, bt, bd; static Str names; static int nnames; static IMap mName, mLevel, mTerm; static uint32_t nl, nt;
static void w(Buf *b, int32_t x) { if (b->n == b->cap) { b->cap = b->cap ? 2 * b->cap : 1 << 16; b->v = xrealloc(b->v, b->cap * sizeof(int32_t)); } b->v[b->n++] = x; }
static int text(const char *s) { str_add(&names, s); str_add(&names, "\n"); return nnames++; }
static int nameOf(int c) {
  uint64_t v; if (c < 0) return -1; if (im_find(&mName, (uint64_t)c, &v)) return (int)v;
  im_insert(&mName, (uint64_t)c, (uint64_t)nnames); return text(name_str(c));
}
static int levelOf(Level *l) {
  uint64_t v; if (!l) return -1; if (im_find(&mLevel, (uint64_t)l->id, &v)) return (int)v;
  int a = levelOf(l->a), b = levelOf(l->b), p = l->kind == L_PARAM ? nameOf(l->p) : -1;
  w(&bl, l->kind); w(&bl, a); w(&bl, b); w(&bl, p);
  im_insert(&mLevel, (uint64_t)l->id, nl); return (int)nl++;
}
static int termOf(Term *t) {
  uint64_t v; if (!t) return -1; if (im_find(&mTerm, (uint64_t)t->id, &v)) return (int)v;
  int a, b, s;
  switch (t->kind) {
    case K_SORT: a = levelOf(t->u.l); w(&bt, K_SORT); w(&bt, a); break;
    case K_CONST: {
      size_t m = smark(); int n = t->u.ls->n, *q = salloc((n ? n : 1) * sizeof(int));
      for (int k = 0; k < n; k++) q[k] = levelOf(t->u.ls->l[k]);
      s = nameOf(t->x); w(&bt, K_CONST); w(&bt, s); w(&bt, n); for (int k = 0; k < n; k++) w(&bt, q[k]);
      srelease(m); break;
    }
    case K_VAR: a = termOf(t->u.c.a); b = termOf(t->u.c.b); w(&bt, K_VAR); w(&bt, t->x); w(&bt, a); w(&bt, b); break;
    case K_APP: case K_LAM: case K_PI: case K_LET: a = termOf(t->u.c.a); b = termOf(t->u.c.b); w(&bt, t->kind); w(&bt, a); w(&bt, b); break;
    case K_LIT: { char *z = mpz_get_str(NULL, 16, t->u.n); s = text(z); free(z); w(&bt, K_LIT); w(&bt, s); break; }
    case K_PROJ: a = termOf(t->u.pj.e); s = nameOf(t->u.pj.s); w(&bt, K_PROJ); w(&bt, s); w(&bt, t->x); w(&bt, a); break;
    default: raise_fail("state of a module: a term that was dropped");
  }
  im_insert(&mTerm, (uint64_t)t->id, nt); return (int)nt++;
}
/* flags, one a word; not there: -1 */
static void bytes(const uint8_t *v, int n) { if (!v) { w(&bd, -1); return; } w(&bd, n); for (int k = 0; k < n; k++) w(&bd, v[k]); }
static void declOut(int c, CDecl *d) {
  int ty = termOf(d->ty), val = d->kind == C_DEF ? termOf(d->value) : -1, lv = levelOf(d->level);
  w(&bd, nameOf(c)); w(&bd, d->kind); w(&bd, d->nlps); for (int k = 0; k < d->nlps; k++) w(&bd, nameOf(d->lps[k]));
  w(&bd, ty); w(&bd, val); w(&bd, lv); w(&bd, d->height); w(&bd, d->np); w(&bd, d->ni); w(&bd, d->isRec);
  w(&bd, d->nctors); for (int k = 0; k < d->nctors; k++) w(&bd, nameOf(d->ctors[k]));
  w(&bd, d->kind == C_CTOR ? nameOf(d->ind) : -1); w(&bd, d->nf); w(&bd, d->nmot); w(&bd, d->nmin); w(&bd, d->k); w(&bd, nameOf(d->recInd)); w(&bd, d->quot);
  w(&bd, d->nrules); for (int k = 0; k < d->nrules; k++) { int r = termOf(d->rules[k].rhs); w(&bd, nameOf(d->rules[k].ctor)); w(&bd, d->rules[k].nf); w(&bd, r); }
  w(&bd, d->bump); w(&bd, d->nseeds); w(&bd, d->rlArity);
  /* what was found out about it already */
  bytes(d->meets, d->nmeets); bytes(d->plain, d->nlps); bytes(d->sortLike, d->nlps);
  int cs = d->cumState == 2 ? 2 : 0, ms = d->monoState == 2 ? 2 : 0;
  w(&bd, cs); w(&bd, d->cumN); w(&bd, d->cumArity); w(&bd, d->nirr); w(&bd, ms);
  bytes(cs ? d->cum : NULL, d->cumN); bytes(cs ? d->irr : NULL, d->nirr); bytes(ms ? d->mono : NULL, d->nlps);
}
void st_write(const char *path) {
  im_init(&mName, 1024); im_init(&mLevel, 1024); im_init(&mTerm, 65536); str_init(&names); nnames = 0; nl = nt = 0; bl.n = bt.n = bd.n = 0;
  IMap last; im_init(&last, 256); for (int k = 0; k < nadded; k++) im_update(&last, (uint64_t)added[k], (uint64_t)k);
  int nd = 0;
  for (int k = 0; k < nadded; k++) { uint64_t v; CDecl *d; if (im_find(&last, (uint64_t)added[k], &v) && (int)v == k && (d = lookup(added[k]))) { declOut(added[k], d); nd++; } }
  for (int k = 0; k < nruled; k++) w(&bd, nameOf(ruled[k]));
  int64_t h[8] = { nnames, names.n, nl, (int64_t)bl.n, nt, (int64_t)bt.n, nd, nruled }, nbd = (int64_t)bd.n;
  FILE *f = fopen(path, "wb");
  bool ok = f && fwrite(h, sizeof h, 1, f) == 1 && fwrite(&nbd, sizeof nbd, 1, f) == 1 && fwrite(names.s ? names.s : "", 1, names.n, f) == (size_t)names.n &&
    fwrite(bl.v, 4, bl.n, f) == bl.n && fwrite(bt.v, 4, bt.n, f) == bt.n && fwrite(bd.v, 4, bd.n, f) == bd.n;
  if (f && fclose(f)) ok = false;
  im_free(&mName); im_free(&mLevel); im_free(&mTerm); im_free(&last); str_free(&names);
  if (!ok) { char s[4200]; snprintf(s, sizeof s, "cannot write %s", path); raise_fail(s); }
}

/* ---- reading ---- */
static const int32_t *rp;
static uint8_t *bytesIn(int *n) { int k = *rp++; if (k < 0) { *n = 0; return NULL; } uint8_t *v = palloc(k ? k : 1); for (int j = 0; j < k; j++) v[j] = (uint8_t)*rp++; *n = k; return v; }
void st_read(const char *path) {
  char err[4200]; snprintf(err, sizeof err, "cannot read %s", path);
  FILE *f = fopen(path, "rb"); int64_t h[8], nbd;
  if (!f || fread(h, sizeof h, 1, f) != 1 || fread(&nbd, sizeof nbd, 1, f) != 1) raise_fail(err);
  size_t nw = (size_t)(h[3] + h[5] + nbd); char *ns = xmalloc((size_t)h[1] + 1); int32_t *ws = xmalloc((nw + 1) * sizeof(int32_t));
  if (fread(ns, 1, (size_t)h[1], f) != (size_t)h[1] || fread(ws, 4, nw, f) != nw) raise_fail(err);
  fclose(f);
  int *nm = xmalloc((size_t)(h[0] + 1) * sizeof(int)); const char **ts = xmalloc((size_t)(h[0] + 1) * sizeof(char *)); char *p = ns;
  for (int k = 0; k < h[0]; k++) { char *e = strchr(p, '\n'); *e = 0; ts[k] = p; nm[k] = -1; p = e + 1; }
#define NAME(i) ({ int i_ = (i); i_ < 0 ? -1 : nm[i_] >= 0 ? nm[i_] : (nm[i_] = name_intern(ts[i_])); })
  Level **ls = xmalloc((size_t)(h[2] + 1) * sizeof(Level *)); Term **tm = xmalloc((size_t)(h[4] + 1) * sizeof(Term *));
#define LV(i) ({ int i_ = (i); i_ < 0 ? NULL : ls[i_]; })
#define TM(i) ({ int i_ = (i); i_ < 0 ? NULL : tm[i_]; })
  rp = ws;
  for (int k = 0; k < h[2]; k++, rp += 4) ls[k] = lv_mk(rp[0], LV(rp[1]), LV(rp[2]), rp[0] == L_PARAM ? NAME(rp[3]) : 0);
  for (int k = 0; k < h[4]; k++) {
    int kind = *rp++;
    switch (kind) {
      case K_SORT: tm[k] = mkSort(ls[*rp++]); break;
      case K_CONST: { size_t m = smark(); int c = NAME(rp[0]), n = rp[1]; Level **q = salloc((n ? n : 1) * sizeof(Level *)); for (int j = 0; j < n; j++) q[j] = ls[rp[2 + j]]; tm[k] = mkConstL(c, q, n); rp += 2 + n; srelease(m); break; }
      case K_VAR: tm[k] = mkVar(rp[0], TM(rp[1]), TM(rp[2])); rp += 3; break;
      case K_APP: tm[k] = mkApp(tm[rp[0]], tm[rp[1]]); rp += 2; break;
      case K_LAM: tm[k] = mkLam(tm[rp[0]], tm[rp[1]]); rp += 2; break;
      case K_PI: tm[k] = mkPi(tm[rp[0]], tm[rp[1]]); rp += 2; break;
      case K_LET: tm[k] = mkLet(tm[rp[0]], tm[rp[1]]); rp += 2; break;
      case K_LIT: { mpz_t z; mpz_init_set_str(z, ts[*rp++], 16); tm[k] = mkLit(z); mpz_clear(z); break; }
      case K_PROJ: tm[k] = mkProj(NAME(rp[0]), rp[1], tm[rp[2]]); rp += 3; break;
      default: raise_fail(err);
    }
  }
  for (int q = 0; q < h[6]; q++) {
    CDecl *d = palloc(sizeof(CDecl)); memset(d, 0, sizeof *d); int c = NAME(*rp++), n;
    d->kind = *rp++; d->nlps = *rp++; d->lps = palloc((d->nlps ? d->nlps : 1) * sizeof(int)); for (int k = 0; k < d->nlps; k++) d->lps[k] = NAME(*rp++);
    d->ty = TM(*rp++); d->value = TM(*rp++); d->level = LV(*rp++); d->height = *rp++; d->np = *rp++; d->ni = *rp++; d->isRec = *rp++;
    d->nctors = *rp++; if (d->nctors) d->ctors = palloc(d->nctors * sizeof(int)); for (int k = 0; k < d->nctors; k++) d->ctors[k] = NAME(*rp++);
    { int i = NAME(*rp++); d->ind = d->kind == C_CTOR ? i : 0; } d->nf = *rp++; d->nmot = *rp++; d->nmin = *rp++; d->k = *rp++; d->recInd = NAME(*rp++); d->quot = *rp++;
    d->nrules = *rp++; if (d->nrules) d->rules = palloc(d->nrules * sizeof(Rule));
    for (int k = 0; k < d->nrules; k++) { d->rules[k].ctor = NAME(rp[0]); d->rules[k].nf = rp[1]; d->rules[k].rhs = tm[rp[2]]; rp += 3; promote(d->rules[k].rhs); }
    d->bump = *rp++; d->nseeds = *rp++; d->rlArity = *rp++;
    d->meets = bytesIn(&d->nmeets); d->plain = bytesIn(&n); d->sortLike = bytesIn(&n);
    d->cumState = *rp++; d->cumN = *rp++; d->cumArity = *rp++; d->nirr = *rp++; d->monoState = *rp++;
    d->cum = bytesIn(&n); { int nn; d->irr = bytesIn(&nn); } d->mono = bytesIn(&n);
    if (d->ty) promote(d->ty);
    if (d->value) promote(d->value);
    addDecl(c, d);
  }
  for (int k = 0; k < h[7]; k++) tc_addEqRule(NAME(*rp++));
#undef NAME
#undef LV
#undef TM
  clearTemp(); free(ns); free(ws); free(nm); free(ts); free(ls); free(tm);
}
