/* Finished derivations reorganized without checking anything again (expounder --post).

     expounder --post OUTDIR LIST [-j N] [-dedup] [-dedup-all] [-unread] [-unused] [-blocks] [-log FILE]

   LIST: one derivation a line. Each is read, and written to OUTDIR under its own name; the
   derivation read is never changed. Three steps, each from file to file:

     1. unpartition: the kept part and the blocks (part.c) put back into one sequence, as expounder
        writes a derivation before it is partitioned: each block's records before the declaration
        that owns it, the blocks' extents in a table at the end;
     2. reduce (only with a reduction asked for): facts left out, then every term and fact that
        nothing kept rests on;
     3. derivation_partition, the step of a normal run.

   Without a reduction the result is the derivation read, byte for byte.

   Reductions:
     -dedup      an equation stated by an earlier fact, in either direction, is not proved again.
                 In the same direction uses go to the earlier one; in the other the fact becomes its
                 sym. The earlier one may rest on no variable that the later one does not
                 (hypotheses as derivation.c, hypsOf, counts them), and must be in the same proof's block
                 or in the kept part: a block's fact used by another block would be moved to the kept
                 part, which a reader holds all the time.
     -dedup-all  the same, over all blocks.
     -unread     the premise that no checker reads: iota's typing of the whole term, etaStruct's
                 equality of the two types. Its place is taken by another premise of the fact, as
                 premises are found by their places.

     -unused     nothing but what no kept record rests on.
     -blocks     a derivation written without blocks (not EXPOUND_SCOPED=3) gets them: what was
                 written between the declaration before a theorem and the theorem's own. For tests:
                 the own typings that an inferred typing rests on are not stated in such a derivation,
                 and may then be in another proof's block.

   What a reader takes from the derivation without its being named is kept: the own typings that an
   inferred typing goes through (sc_module.ML, premises_of), the types of applications (tyof) on the
   way, and the first structural typing of a marked proof (sem_cert.ML, proof_typing). */
#include "part.h"
#include <windows.h>

typedef struct { bool dedup, across, unread, unused, blocks; } Opts;
typedef struct {
  long terms, facts, termsOut, factsOut;
  long same, flipped;          /* equations stated before in that direction, made a sym */
  long unread;                 /* premises replaced */
  long hypsDiffer;             /* equations stated before, resting on other variables */
  long away;                    /* equations stated before in another block only */
} Stats;

static void lineRec(CW *w, const char *s, size_t n) {
  Rec x; memset(&x, 0, sizeof x); x.k = 'x'; x.s = s; x.slen = n; cw_rec(w, &x);
}
static bool isRec(const Rec *r, const char *tag) {
  size_t n = strlen(tag); return r->k == 'x' && r->slen >= n && memcmp(r->s, tag, n) == 0;
}

/* a derivation's first record, the rule for its levels: copied, if this program knows it. NULL in a derivation from before there was one */
static char *entryOf(const Rec *r) {
  if (!mode_isKnown(r->s, r->slen)) fatal("post: %s: not a rule and version of this program", r->s);
  return xstrdup(r->s);
}
/* a writer of an ordered derivation, the rules' codes those of the one read, defined at its start, after the entry */
static void openOut(CW *w, FILE *o, CR *c, char *entry) {
  memset(w, 0, sizeof *w);
  setvbuf(o, NULL, _IOFBF, 1 << 20);
  cw_init_seq(w, o, 0, 0);
  if (entry) { lineRec(w, entry, strlen(entry)); free(entry); }
  for (int k = 0; k < c->nrules; k++) if (c->rules[k]) cw_known_rule(w, k, c->rules[k]);
  cw_redefine(w, 0);
}
static void closeOut(CW *w, FILE *o, const char *path) {
  bool bad = ferror(o) != 0;
  if (fclose(o) != 0 || bad) fatal("post: cannot write %s", path);
  cw_reset_rules(w); free(w->rules); im_free(&w->ruleByPtr);
}
static CR *newCR(FILE *f, uint64_t off) {
  CR *c = xcalloc(1, sizeof(CR)); cr_init(c, f); fseeko64(f, (long long)off, SEEK_SET); cr_seek(c, f, off); return c;
}
static void freeCR(CR *c) { free(c->rules); free(c->sb[0]); for (int k = 0; k < 3; k++) free(c->lb[k]); free(c); }
static void trailer(CW *w, FILE *o, const long long *off0, const long long *off1, int nb) {
  long long first = ftello64(o);
  for (int b = 0; b < nb; b++) {
    char t[128]; int n = snprintf(t, sizeof t, "(s %lld %lld 0 0 0 0)", off0[b], off1[b]); lineRec(w, t, (size_t)n);
  }
  char t[64]; int n = snprintf(t, sizeof t, "(sx %020lld %010d)", first, nb); lineRec(w, t, (size_t)n);
}

/* ---------------- 1: the blocks back in their places ---------------- */
typedef struct { long long off0, off1; long t0, t1, f0, f1; char *owner; } Blk;

/* the table of a partitioned derivation; -1: not one */
static int splitTable(FILE *f, long long size, Blk **out, long long *firstOut) {
  char tail[65]; long long at = size > 64 ? size - 64 : 0;
  fseeko64(f, at, SEEK_SET);
  size_t got = fread(tail, 1, (size_t)(size - at), f); tail[got] = 0;
  char *sy = NULL;
  for (size_t i = 0; i + 4 <= got; i++) if (memcmp(tail + i, "(sy ", 4) == 0) sy = tail + i;
  long long first; int count;
  if (!sy || sscanf(sy, "(sy %lld %d)", &first, &count) != 2) return -1;
  Blk *b = xcalloc((size_t)count + 1, sizeof *b); int n = 0, no = 0;
  CR *c = newCR(f, (uint64_t)first);
  Rec r;
  while (cr_next(c, &r)) {
    if (isRec(&r, "(s ")) {
      if (n == count) fatal("post: more blocks than %d", count);
      if (sscanf(r.s, "(s %lld %lld %ld %ld %ld %ld)", &b[n].off0, &b[n].off1, &b[n].t0, &b[n].t1, &b[n].f0, &b[n].f1) != 6) fatal("post: %s", r.s);
      n++;
    } else if (isRec(&r, "(so")) {
      if (no >= n) fatal("post: an owner before its block");
      if (r.slen > 5) { b[no].owner = xmalloc(r.slen); memcpy(b[no].owner, r.s + 4, r.slen - 5); b[no].owner[r.slen - 5] = 0; }
      no++;
    }
  }
  if (n != count || no != count) fatal("post: the table of blocks (%d, %d of %d)", n, no, count);
  freeCR(c);
  *out = b; *firstOut = first;
  return count;
}

/* numbers in the partitioned derivation to those in sequence */
typedef struct { CW w; long K, FK; int32_t *kT, *kF, *bT, *bF; long capT, capF; long nt, nf; long *ls, *aux; int lcap, acap; } Un;
static long uT(const Un *u, long i) {
  long x = i < 1 ? 0 : i <= u->K ? u->kT[i] : i - u->K <= u->capT ? u->bT[i - u->K] : 0;
  if (x <= 0) fatal("post: a term %ld not there yet", i);
  return x;
}
static long uF(const Un *u, long i) {
  long x = i < 1 ? 0 : i <= u->FK ? u->kF[i] : i - u->FK <= u->capF ? u->bF[i - u->FK] : 0;
  if (x <= 0) fatal("post: a fact %ld not there yet", i);
  return x;
}
static void uPut(Un *u, const Rec *r) {
  Rec m = *r;
  switch (r->k) {
    case 't':
      switch (r->tk) {
        case K_VAR: m.a = uT(u, r->a); if (r->hasB) m.b = uT(u, r->b); break;
        case K_APP: case K_LAM: case K_PI: case K_LET: m.a = uT(u, r->a); m.b = uT(u, r->b); break;
        case K_PROJ: m.a = uT(u, r->a); break;
        default: break;
      }
      m.id = ++u->nt;
      if (r->id <= u->K) u->kT[r->id] = (int32_t)m.id;
      else { if (r->id - u->K > u->capT) fatal("post: a block's term %ld", r->id); u->bT[r->id - u->K] = (int32_t)m.id; }
      break;
    case 'p': case 'q': m.id = uT(u, r->id); break;
    case 'e': case 'y':
      if (r->nls > u->lcap) { u->lcap = r->nls + 64; u->ls = xrealloc(u->ls, (size_t)u->lcap * sizeof(long)); }
      if (r->naux > u->acap) { u->acap = r->naux + 64; u->aux = xrealloc(u->aux, (size_t)u->acap * sizeof(long)); }
      for (int k = 0; k < r->nls; k++) u->ls[k] = r->ls[k] < 0 ? -uT(u, -r->ls[k] - 1) - 1 : uF(u, r->ls[k]);
      for (int k = 0; k < r->naux; k++) u->aux[k] = uT(u, r->aux[k]);
      m.ls = u->ls; m.aux = u->aux; m.lhs = uT(u, r->lhs); m.rhs = uT(u, r->rhs);
      m.id = ++u->nf;
      if (r->id <= u->FK) u->kF[r->id] = (int32_t)m.id;
      else { if (r->id - u->FK > u->capF) fatal("post: a block's fact %ld", r->id); u->bF[r->id - u->FK] = (int32_t)m.id; }
      break;
    default: break;
  }
  cw_rec(&u->w, &m);
}
/* the value and roots of a declaration (its text, or a block's (dv ..)), with the numbers in sequence */
static void uValue(const Un *u, Str *b, const Decl *d) {
  if (d->hasV) str_addf(b, " %ld", uT(u, d->v));
  str_add(b, " (");
  for (int k = 0; k < d->nroots; k++) cpart_putRefl(b, d->rootRefl[k], d->rootRefl[k] ? uT(u, d->roots[k]) : uF(u, d->roots[k]));
  str_add(b, ")");
}
/* block b's records; the value and roots at its end to v (if it has them) */
static void uBlock(Un *u, FILE *f, CR *kept, const Blk *b, Str *v, bool *hasV) {
  CR *c = newCR(f, (uint64_t)b->off0);
  c->rules = xmalloc((size_t)(kept->nrules + 1) * sizeof(char *)); memcpy(c->rules, kept->rules, (size_t)kept->nrules * sizeof(char *));
  c->nrules = c->caprules = kept->nrules; c->seq = true; c->prevT = b->t0; c->prevF = b->f0;
  if (b->t0 != u->K || b->f0 != u->FK) fatal("post: a block numbered from %ld, %ld", b->t0, b->f0);
  Rec r; *hasV = false;
  while (cr_offset(c) < (uint64_t)b->off1 && cr_next(c, &r)) {
    if (isRec(&r, "(dv ")) {
      /* parsed as a declaration without kind, parameters and type */
      Str t; str_init(&t);
      const char *q = r.s + 4, *e = r.s + r.slen;
      if (*q != '"') fatal("post: %.80s", r.s);
      for (q++; q < e && *q != '"'; q++) if (*q == '\\') q++;
      q++;
      str_add(&t, "(d "); str_addn(&t, r.s + 4, (size_t)(q - (r.s + 4))); str_add(&t, " thm () 1"); str_addn(&t, q, (size_t)(e - q));
      Decl d; if (!cpart_parseDecl(t.s, t.n, &d)) fatal("post: a block's value: %.80s", r.s);
      uValue(u, v, &d); *hasV = true;
      str_free(&t);
    } else uPut(u, &r);
  }
  if (c->prevT != b->t1 || c->prevF != b->f1) fatal("post: a block with %ld terms and %ld facts for %ld and %ld", c->prevT, c->prevF, b->t1, b->f1);
  freeCR(c);
}
/* false: in has no blocks, nothing written */
static bool unpartition(const char *in, const char *out) {
  FILE *f = fopen(in, "rb"); if (!f) fatal("post: cannot read %s", in);
  fseeko64(f, 0, SEEK_END); long long size = ftello64(f);
  Blk *bl = NULL; long long first = 0; int nb = splitTable(f, size, &bl, &first);
  if (nb <= 0) { fclose(f); free(bl); return false; }
  /* the blocks are read by a handle of their own while the kept part is */
  FILE *f2 = fopen(in, "rb"); if (!f2) fatal("post: cannot read %s", in);
  Un *u = xcalloc(1, sizeof *u);
  u->K = bl[0].t0; u->FK = bl[0].f0;
  for (int b = 0; b < nb; b++) {
    if (bl[b].t1 - u->K > u->capT) u->capT = bl[b].t1 - u->K;
    if (bl[b].f1 - u->FK > u->capF) u->capF = bl[b].f1 - u->FK;
  }
  u->kT = xcalloc((size_t)u->K + 2, 4); u->kF = xcalloc((size_t)u->FK + 2, 4);
  u->bT = xcalloc((size_t)u->capT + 2, 4); u->bF = xcalloc((size_t)u->capF + 2, 4);
  FILE *o = fopen(out, "wb"); if (!o) fatal("post: cannot write %s", out);
  long long *off0 = xcalloc((size_t)nb, 8), *off1 = xcalloc((size_t)nb, 8);
  CR *c = newCR(f, 0);
  int next = 0; bool opened = false; char *entry = NULL; long long end = bl[0].off0;
  Rec r;
  while (cr_offset(c) < (uint64_t)end && cr_next(c, &r)) {
    if (r.k == 'x' && mode_isEntry(r.s, r.slen)) { entry = entryOf(&r); continue; }
    /* the rules' codes come first */
    if (!opened) { openOut(&u->w, o, c, entry); opened = true; }
    if (!isRec(&r, "(d ")) { uPut(u, &r); continue; }
    Decl d; if (!cpart_parseDecl(r.s, r.slen, &d)) fatal("post: a declaration: %.80s", r.s);
    int own = -1;
    /* the next block with an owner is this one's? then it and those without one before it go here */
    if (!d.hasV && d.nroots == 0) {
      int b = next; while (b < nb && !bl[b].owner) b++;
      if (b < nb && strlen(bl[b].owner) == d.nameLen && memcmp(bl[b].owner, d.name, d.nameLen) == 0) own = b;
    }
    Str t; str_init(&t); Str v; str_init(&v); bool hasV = false;
    if (own >= 0) for (; next <= own; next++) {
      off0[next] = ftello64(o); uBlock(u, f2, c, &bl[next], &v, &hasV); off1[next] = ftello64(o);
      if (hasV != (next == own)) fatal("post: the value of block %d", next);
    }
    cpart_declHead(&t, &d, uT(u, d.ty));
    if (own >= 0) str_addn(&t, v.s, v.n); else uValue(u, &t, &d);
    if (d.restLen) { str_add(&t, " "); str_addn(&t, d.rest, d.restLen); }
    str_add(&t, ")");
    lineRec(&u->w, t.s, t.n);
    str_free(&t); str_free(&v);
  }
  if (!opened) openOut(&u->w, o, c, entry);
  if (c->prevT != u->K || c->prevF != u->FK) fatal("post: %s: the kept part has %ld terms and %ld facts for %ld and %ld", in, c->prevT, c->prevF, u->K, u->FK);
  for (; next < nb; next++) {
    if (bl[next].owner) fatal("post: %s: the block of %s without its declaration", in, bl[next].owner);
    Str v; str_init(&v); bool hasV;
    off0[next] = ftello64(o); uBlock(u, f2, c, &bl[next], &v, &hasV); off1[next] = ftello64(o); str_free(&v);
  }
  trailer(&u->w, o, off0, off1, nb);
  closeOut(&u->w, o, out);
  freeCR(c); fclose(f); fclose(f2);
  for (int b = 0; b < nb; b++) free(bl[b].owner);
  free(bl); free(off0); free(off1); free(u->kT); free(u->kF); free(u->bT); free(u->bF); free(u->ls); free(u->aux); free(u);
  return true;
}

/* ---------------- sets of variables ---------------- */
/* sorted arrays of variables' nodes, each set once, 0 the empty one; unions and removals kept */
typedef struct { Vec off, data; KMap byHash; IMap un, rem; uint32_t *tmp; size_t ctmp; } Sets;
static void setsInit(Sets *s) {
  vinit(&s->off, 8); vinit(&s->data, 4); km_init(&s->byHash, 1024); im_init(&s->un, 1024); im_init(&s->rem, 1024);
  s->tmp = NULL; s->ctmp = 0;
  *(uint64_t *)vpush(&s->off) = 0; *(uint64_t *)vpush(&s->off) = 0;
}
static void setsFree(Sets *s) { vfree(&s->off); vfree(&s->data); km_free(&s->byHash); im_free(&s->un); im_free(&s->rem); free(s->tmp); }
static void setsTmp(Sets *s, size_t n) { if (n > s->ctmp) { s->ctmp = 2 * n + 64; s->tmp = xrealloc(s->tmp, 4 * s->ctmp); } }
static uint32_t setOf(Sets *s, size_t n) {   /* of tmp[0..n) */
  if (n == 0) return 0;
  uint64_t a = n, b = ~(uint64_t)n;
  for (size_t i = 0; i < n; i++) { a = mix64(a ^ s->tmp[i]); b = mix64(b + s->tmp[i] * 0x9e3779b97f4a7c15ULL); }
  if (a == UINT64_MAX) a--;
  uint64_t v; if (km_find(&s->byHash, a, b, &v)) return (uint32_t)v;
  uint32_t id = (uint32_t)(s->off.n - 1);
  for (size_t i = 0; i < n; i++) *(uint32_t *)vpush(&s->data) = s->tmp[i];
  *(uint64_t *)vpush(&s->off) = s->data.n;
  km_insert(&s->byHash, a, b, id);
  return id;
}
#define SETLO(s, i) VAT((s)->off, uint64_t, i)
#define SETHI(s, i) VAT((s)->off, uint64_t, (i) + 1)
static uint32_t setUnion(Sets *s, uint32_t a, uint32_t b) {
  if (a == b || b == 0) return a;
  if (a == 0) return b;
  if (a > b) { uint32_t t = a; a = b; b = t; }
  uint64_t key = pair_key(a, b), v;
  if (im_find(&s->un, key, &v)) return (uint32_t)v;
  uint64_t i = SETLO(s, a), ie = SETHI(s, a), j = SETLO(s, b), je = SETHI(s, b); size_t n = 0;
  setsTmp(s, (size_t)(ie - i + je - j));
  const uint32_t *D = s->data.p;
  while (i < ie && j < je) { uint32_t x = D[i], y = D[j]; s->tmp[n++] = x < y ? x : y; if (x <= y) i++; if (y <= x) j++; }
  while (i < ie) s->tmp[n++] = D[i++];
  while (j < je) s->tmp[n++] = D[j++];
  uint32_t r = setOf(s, n);
  im_insert(&s->un, key, r);
  return r;
}
/* without the nodes of the variable x (its index; ix: the terms' indices) */
static uint32_t setWithout(Sets *s, uint32_t a, int32_t x, const int32_t *ix) {
  if (a == 0) return 0;
  uint64_t key = pair_key(a, (uint32_t)x), v;
  if (im_find(&s->rem, key, &v)) return (uint32_t)v;
  uint64_t i = SETLO(s, a), ie = SETHI(s, a); size_t n = 0;
  setsTmp(s, (size_t)(ie - i));
  const uint32_t *D = s->data.p;
  for (; i < ie; i++) if (ix[D[i]] != x) s->tmp[n++] = D[i];
  uint32_t r = setOf(s, n);
  im_insert(&s->rem, key, r);
  return r;
}
static bool setSub(Sets *s, uint32_t a, uint32_t b) { return a == b || a == 0 || (b != 0 && setUnion(s, a, b) == b); }

/* ---------------- 2: what is left out ---------------- */
enum { R_OTHER, R_SYMR, R_BIND, R_LAMR, R_INFR, R_CONVR, R_TYOFR, R_MISS, R_IOTAR, R_ESTR };
/* a rule's class; structural: a typing that can be a marked proof's (sem_cert.ML, structural_proof) */
static int ruleClass(const char *r, bool eq, bool *structural) {
  *structural = !eq && (!strcmp(r, "app") || !strcmp(r, "lam") || !strcmp(r, "let") || !strcmp(r, "proj"));
  if (!strcmp(r, "missing")) return R_MISS;
  if (eq) return !strcmp(r, "sym") ? R_SYMR : !strcmp(r, "binder") || !strcmp(r, "eta") || !strcmp(r, "subPi") || !strcmp(r, "subStage") || !strcmp(r, "stageEq") ? R_BIND
    : !strcmp(r, "iota") ? R_IOTAR : !strcmp(r, "etaStruct") ? R_ESTR : R_OTHER;
  return !strcmp(r, "lam") || !strcmp(r, "pi") || !strcmp(r, "let") ? R_LAMR : !strcmp(r, "infer") || !strcmp(r, "inferu") ? R_INFR
    : !strcmp(r, "conv") || !strcmp(r, "tyconv") ? R_CONVR : !strcmp(r, "tyof") ? R_TYOFR : R_OTHER;
}

typedef struct { uint32_t l, r; uint64_t at; int32_t np, na, blk; uint8_t cls, eq, str; } F;   /* at: premises, then aux, in pool */
typedef struct { uint32_t a, b; int32_t x; uint8_t k, mark; } T;

static void reduce(const char *in, const char *out, Opts o, Stats *st) {
  FILE *f = fopen(in, "rb"); if (!f) fatal("post: cannot read %s", in);
  fseeko64(f, 0, SEEK_END); long long size = ftello64(f);
  /* the blocks' extents */
  long long *e0 = NULL, *e1 = NULL, first = size; int nb = 0;
  { char tail[65]; long long at = size > 64 ? size - 64 : 0; fseeko64(f, at, SEEK_SET);
    size_t got = fread(tail, 1, (size_t)(size - at), f); tail[got] = 0; char *sx = NULL;
    for (size_t i = 0; i + 4 <= got; i++) if (memcmp(tail + i, "(sx ", 4) == 0) sx = tail + i;
    if (sx && sscanf(sx, "(sx %lld %d)", &first, &nb) == 2) {
      e0 = xcalloc((size_t)nb + 1, 8); e1 = xcalloc((size_t)nb + 1, 8); int n = 0;
      CR *c = newCR(f, (uint64_t)first); Rec r;
      while (cr_next(c, &r)) if (isRec(&r, "(s ") && n < nb) { if (sscanf(r.s, "(s %lld %lld", &e0[n], &e1[n]) == 2) n++; }
      if (n != nb) fatal("post: the table of blocks (%d of %d)", n, nb);
      freeCR(c);
    } else { first = size; nb = 0; } }
  bool make = o.blocks && nb == 0; int capb = 0; long long lastD = 0;

  Vec ts, fs, pool, roots; vinit(&ts, sizeof(T)); vinit(&fs, sizeof(F)); vinit(&pool, 4);
  vinit(&roots, 8);            /* id << 1 | fact */
  memset(vpush(&ts), 0, sizeof(T)); memset(vpush(&fs), 0, sizeof(F));
  CR *c = newCR(f, 0); Rec r; int bi = 0; char *entry = NULL;
  int cls[1024]; bool strc[1024]; const char *known[1024]; memset(known, 0, sizeof known);
  while (cr_offset(c) < (uint64_t)first && cr_next(c, &r)) {
    long long pos = (long long)c->recOff;
    while (bi < nb && pos >= e1[bi]) bi++;
    int cur = bi < nb && pos >= e0[bi] ? bi : -1;
    switch (r.k) {
      case 't': {
        T *t = vpush(&ts); memset(t, 0, sizeof *t); t->k = (uint8_t)r.tk;
        switch (r.tk) {
          case K_VAR: t->x = (int32_t)r.x; t->a = (uint32_t)r.a; t->b = r.hasB ? (uint32_t)r.b : 0; break;
          case K_APP: case K_LAM: case K_PI: case K_LET: t->a = (uint32_t)r.a; t->b = (uint32_t)r.b; break;
          case K_PROJ: t->a = (uint32_t)r.a; break;
          default: break;
        }
        break;
      }
      case 'p': VAT(ts, T, r.id).mark = 1; break;
      case 'q': VAT(ts, T, r.id).mark = 2; break;
      case 'e': case 'y': {
        F *x = vpush(&fs); x->l = (uint32_t)r.lhs; x->r = (uint32_t)r.rhs; x->np = r.nls; x->na = r.naux; x->blk = cur; x->eq = r.k == 'e';
        int k = 0; uintptr_t key = (uintptr_t)r.rule ^ (r.k == 'e');   /* names are interned */
        for (k = 0; k < 1024 && known[k] && known[k] != (const char *)key; k++) ;
        if (k == 1024) fatal("post: too many rules");
        if (!known[k]) { known[k] = (const char *)key; cls[k] = ruleClass(r.rule, r.k == 'e', &strc[k]); }
        x->cls = (uint8_t)cls[k]; x->str = strc[k]; x->at = pool.n;
        long p0 = 0, pn = -1;
        if (o.unread && x->cls == R_IOTAR && r.nls >= 2) { pn = 1; p0 = r.ls[0]; }
        if (o.unread && x->cls == R_ESTR && r.nnums >= 1 && r.nls > 1 + r.nums[0]) { pn = 0; p0 = r.ls[1 + r.nums[0]]; }
        if (pn >= 0) st->unread++;
        for (int j = 0; j < r.nls; j++) *(int32_t *)vpush(&pool) = (int32_t)(j == pn ? p0 : r.ls[j]);
        for (int j = 0; j < r.naux; j++) *(int32_t *)vpush(&pool) = (int32_t)r.aux[j];
        break;
      }
      case 'x':
        if (mode_isEntry(r.s, r.slen)) entry = entryOf(&r);
        else if (isRec(&r, "(d ")) {
          Decl d; if (!cpart_parseDecl(r.s, r.slen, &d)) fatal("post: a declaration: %.80s", r.s);
          if (make && lastD > 0 && pos > lastD && d.kindLen == 3 && memcmp(d.kind, "thm", 3) == 0) {
            if (nb == capb) { capb = capb ? 2 * capb : 64; e0 = xrealloc(e0, (size_t)capb * 8); e1 = xrealloc(e1, (size_t)capb * 8); }
            e0[nb] = lastD; e1[nb++] = pos; bi = nb;
          }
          lastD = (long long)cr_offset(c);
          *(uint64_t *)vpush(&roots) = (uint64_t)d.ty << 1;
          if (d.hasV) *(uint64_t *)vpush(&roots) = (uint64_t)d.v << 1;
          for (int k = 0; k < d.nroots; k++) *(uint64_t *)vpush(&roots) = (uint64_t)d.roots[k] << 1 | (d.rootRefl[k] ? 0 : 1);
        } else if (isRec(&r, "(i ")) lastD = (long long)cr_offset(c);   /* it goes with the declaration before it */
        break;
      default: break;
    }
  }
  long nt = (long)ts.n - 1, nf = (long)fs.n - 1;
  T *t = ts.p; F *fa = fs.p; int32_t *P = pool.p;
  uint32_t *rep = xcalloc((size_t)nf + 1, 4);     /* the earlier fact that stands for it; 0: itself */
  uint8_t *flip = xcalloc((size_t)nf + 1, 1);     /* now the sym of its only premise */

  if (o.dedup) {
    Sets S; setsInit(&S);
    int32_t *ix = xmalloc(((size_t)nt + 1) * 4); ix[0] = 0;
    uint32_t *vs = xcalloc((size_t)nt + 1, 4), *hs = xcalloc((size_t)nf + 1, 4);
    for (long i = 1; i <= nt; i++) {
      ix[i] = t[i].x;
      switch (t[i].k) {
        case K_VAR: {
          setsTmp(&S, 1); S.tmp[0] = (uint32_t)i;
          uint32_t v = setOf(&S, 1); v = setUnion(&S, v, vs[t[i].a]); vs[i] = setUnion(&S, v, vs[t[i].b]); break; }
        case K_APP: vs[i] = setUnion(&S, vs[t[i].a], vs[t[i].b]); break;
        case K_LAM: case K_PI: case K_LET: {
          const T *x = &t[t[i].a];
          vs[i] = setUnion(&S, setUnion(&S, vs[x->a], vs[x->b]), setWithout(&S, vs[t[i].b], x->x, ix)); break; }
        case K_PROJ: vs[i] = vs[t[i].a]; break;
        default: break;
      }
    }
    /* the equations by their sides: of the kept part, of the block being gone through */
    IMap G, B; im_init(&G, 4096); im_init(&B, 1024); int inB = -1;
    IMap away; im_init(&away, 4096);     /* counted only */
    for (long i = 1; i <= nf; i++) {
      F *x = &fa[i];
      for (int k = 0; k < x->np; k++) { int32_t p = P[x->at + (uint64_t)k]; if (p > 0 && rep[p]) P[x->at + (uint64_t)k] = (int32_t)rep[p]; }
      uint32_t ends = setUnion(&S, vs[x->l], vs[x->r]), h = 0;
      if (x->cls != R_INFR) {
        for (int k = 0; k < x->np; k++) { int32_t p = P[x->at + (uint64_t)k]; h = setUnion(&S, h, p < 0 ? vs[-p - 1] : hs[p]); }
        if (x->cls == R_BIND) for (int k = 0; k < x->na; k++) h = setWithout(&S, h, ix[P[x->at + (uint64_t)(x->np + k)]], ix);
        if (x->cls == R_LAMR && (t[x->l].k == K_LAM || t[x->l].k == K_PI || t[x->l].k == K_LET)) h = setWithout(&S, h, ix[t[x->l].a], ix);
      }
      h = setUnion(&S, h, ends); hs[i] = h;
      if (!x->eq || x->l == x->r || x->cls == R_MISS) continue;
      int blk = o.across ? -1 : x->blk;
      if (blk >= 0 && blk != inB) { im_clear(&B); inB = blk; }
      uint64_t key = pair_key(x->l, x->r), back = pair_key(x->r, x->l), v;
      #define LOOK(k) ((blk >= 0 && im_find(&B, (k), &v)) || im_find(&G, (k), &v))
      bool there = false;
      if (LOOK(key)) {
        if (setSub(&S, hs[v], h)) { rep[i] = (uint32_t)v; st->same++; continue; }
        there = true;
      }
      if (x->cls != R_SYMR && LOOK(back)) {
        if (setSub(&S, hs[v], h)) {
          /* its room in the pool holds one premise unless it had none */
          if (x->np + x->na < 1) { x->at = pool.n; vpush(&pool); P = pool.p; }
          P[x->at] = (int32_t)v; x->np = 1; x->na = 0; x->cls = R_SYMR; flip[i] = 1; st->flipped++;
        } else there = true;
      }
      if (there) st->hypsDiffer++;
      else if (!o.across && !flip[i] && (im_find(&away, key, &v) || (x->cls != R_SYMR && im_find(&away, back, &v)))) st->away++;
      if (!o.across) im_update(&away, key, (uint64_t)i);
      /* the first one stays, unless this one rests on less */
      if (!LOOK(key) || setSub(&S, h, hs[v])) im_update(blk >= 0 ? &B : &G, key, (uint64_t)i);
      #undef LOOK
    }
    im_free(&G); im_free(&B); im_free(&away); setsFree(&S); free(ix); free(vs); free(hs);
  }

  /* what is needed: from the last fact back, as a fact rests on earlier ones; again while a typing
     found without its being named (own, first structural) adds something */
  uint32_t *own = xcalloc((size_t)nt + 1, 4), *str = xcalloc((size_t)nt + 1, 4);
  for (long i = nf; i >= 1; i--) if (!fa[i].eq && !rep[i]) {
    if (fa[i].cls != R_INFR && fa[i].cls != R_CONVR && fa[i].cls != R_TYOFR && fa[i].cls != R_MISS) own[fa[i].l] = (uint32_t)i;
    if (fa[i].str && t[fa[i].l].mark) str[fa[i].l] = (uint32_t)i;
  }
  uint8_t *lT = xcalloc((size_t)nt + 1, 1), *lF = xcalloc((size_t)nf + 1, 1), *seen = xcalloc((size_t)nt + 1, 1);   /* lF: 1 needed, 2 gone through */
  Vec stk; vinit(&stk, 4);
  #define PUSH(x) (*(uint32_t *)vpush(&stk) = (uint32_t)(x))
  #define POP() (((uint32_t *)stk.p)[--stk.n])
  #define NEEDT(x) do { PUSH(x); while (stk.n) { uint32_t y_ = POP(); if (!y_ || lT[y_]) continue; lT[y_] = 1; \
      switch (t[y_].k) { case K_VAR: case K_APP: case K_LAM: case K_PI: case K_LET: PUSH(t[y_].a); PUSH(t[y_].b); break; case K_PROJ: PUSH(t[y_].a); break; default: break; } } } while (0)
  for (size_t k = 0; k < roots.n; k++) {
    uint64_t x = VAT(roots, uint64_t, k); long id = (long)(x >> 1);
    if (x & 1) lF[rep[id] ? rep[id] : id] = 1; else NEEDT(id);
  }
  for (bool more = true; more; ) {
    more = false;
    for (long i = nf; i >= 1; i--) {
      F *x = &fa[i];
      if (rep[i] || lF[i] == 2) continue;
      if (!lF[i] && !(x->cls == R_TYOFR && seen[x->l]) && !(str[x->l] == (uint32_t)i && lT[x->l])) continue;
      lF[i] = 2; more = true;
      NEEDT(x->l); NEEDT(x->r);
      for (int k = 0; k < x->np; k++) { int32_t p = P[x->at + (uint64_t)k]; if (p < 0) NEEDT(-p - 1); else if (!lF[p]) lF[p] = 1; }
      for (int k = 0; k < x->na; k++) NEEDT(P[x->at + (uint64_t)(x->np + k)]);
      if (x->cls != R_INFR) continue;
      /* sc_module.ML, premises_of: the term's parts, each up to its own typing */
      #define PARTS(y) do { const T *n_ = &t[y]; switch (n_->k) { \
          case K_APP: PUSH(n_->a); PUSH(n_->b); break; case K_LAM: case K_LET: PUSH(n_->b); break; \
          case K_PI: PUSH(t[n_->a].a); PUSH(n_->b); break; case K_VAR: if (n_->b) PUSH(n_->b); break; default: break; } } while (0)
      seen[x->l] |= 2;
      PARTS(x->l);
      while (stk.n) {
        uint32_t y = POP();
        if (seen[y] & 1) continue;
        uint32_t q = own[y];
        if (q && q >= (uint32_t)i) { if (seen[y] & 2) continue; seen[y] |= 2; PARTS(y); continue; }
        seen[y] |= 1;
        if (q) { if (!lF[q]) lF[q] = 1; } else PARTS(y);
      }
    }
  }
  vfree(&stk); free(own); free(str); free(seen);

  /* written again */
  int32_t *nT = xcalloc((size_t)nt + 1, 4), *nF = xcalloc((size_t)nf + 1, 4);
  long kt = 0, kf = 0;
  for (long i = 1; i <= nt; i++) if (lT[i]) nT[i] = (int32_t)++kt;
  for (long i = 1; i <= nf; i++) if (lF[i]) nF[i] = (int32_t)++kf;
  for (long i = 1; i <= nf; i++) if (rep[i]) nF[i] = nF[rep[i]];
  st->terms = nt; st->facts = nf; st->termsOut = kt; st->factsOut = kf;
  FILE *g = fopen(out, "wb"); if (!g) fatal("post: cannot write %s", out);
  CW w; openOut(&w, g, c, entry); freeCR(c);
  c = newCR(f, 0); bi = 0; bool open = false;
  long long *o0 = xcalloc((size_t)nb + 1, 8), *o1 = xcalloc((size_t)nb + 1, 8);
  long *ls = NULL, *aux = NULL; int lcap = 0, acap = 0;
  const char *symName = name_str(name_intern("sym"));
  while (cr_offset(c) < (uint64_t)first && cr_next(c, &r)) {
    long long pos = (long long)c->recOff;
    while (bi < nb && pos >= e1[bi]) { if (!open) o0[bi] = ftello64(g); o1[bi] = ftello64(g); open = false; bi++; }
    if (bi < nb && !open && pos >= e0[bi]) { o0[bi] = ftello64(g); open = true; }
    Rec m = r;
    switch (r.k) {
      case 't':
        if (!lT[r.id]) break;
        m.id = nT[r.id];
        switch (r.tk) {
          case K_VAR: m.a = nT[r.a]; if (r.hasB) m.b = nT[r.b]; break;
          case K_APP: case K_LAM: case K_PI: case K_LET: m.a = nT[r.a]; m.b = nT[r.b]; break;
          case K_PROJ: m.a = nT[r.a]; break;
          default: break;
        }
        cw_rec(&w, &m); break;
      case 'p': case 'q': if (lT[r.id]) { m.id = nT[r.id]; cw_rec(&w, &m); } break;
      case 'e': case 'y': {
        if (!lF[r.id]) break;
        const F *x = &fa[r.id];
        if (x->np > lcap) { lcap = x->np + 64; ls = xrealloc(ls, (size_t)lcap * sizeof(long)); }
        if (x->na > acap) { acap = x->na + 64; aux = xrealloc(aux, (size_t)acap * sizeof(long)); }
        for (int k = 0; k < x->np; k++) { int32_t p = P[x->at + (uint64_t)k]; ls[k] = p < 0 ? -(long)nT[-p - 1] - 1 : (long)nF[p]; }
        for (int k = 0; k < x->na; k++) aux[k] = nT[P[x->at + (uint64_t)(x->np + k)]];
        m.id = nF[r.id]; m.lhs = nT[r.lhs]; m.rhs = nT[r.rhs]; m.ls = ls; m.nls = x->np; m.aux = aux; m.naux = x->na;
        if (flip[r.id]) { m.rule = symName; m.nnums = 0; }
        cw_rec(&w, &m); break;
      }
      case 'x':
        if (mode_isEntry(r.s, r.slen)) break;
        if (isRec(&r, "(d ")) {
          Decl d; cpart_parseDecl(r.s, r.slen, &d);
          Str b; str_init(&b); cpart_declHead(&b, &d, nT[d.ty]);
          if (d.hasV) str_addf(&b, " %ld", (long)nT[d.v]);
          str_add(&b, " (");
          /* as derivation.c writes them, without a space first */
          for (int k = 0; k < d.nroots; k++) str_addf(&b, "%s%s%ld", k ? " " : "", d.rootRefl[k] ? "=" : "", (long)(d.rootRefl[k] ? nT[d.roots[k]] : nF[d.roots[k]]));
          str_add(&b, ")");
          if (d.restLen) { str_add(&b, " "); str_addn(&b, d.rest, d.restLen); }
          str_add(&b, ")"); lineRec(&w, b.s, b.n); str_free(&b);
        } else cw_rec(&w, &m);
        break;
      default: break;
    }
  }
  for (; bi < nb; bi++) { if (!open) o0[bi] = ftello64(g); o1[bi] = ftello64(g); open = false; }
  if (nb) trailer(&w, g, o0, o1, nb);
  closeOut(&w, g, out);
  freeCR(c); fclose(f);
  free(ls); free(aux); free(o0); free(o1); free(e0); free(e1); free(nT); free(nF); free(lT); free(lF); free(rep); free(flip);
  vfree(&ts); vfree(&fs); vfree(&pool); vfree(&roots);
}

/* ---------------- the driver ---------------- */
static char **P_list; static int P_n; static volatile long P_next = 0;
static const char *P_out; static Opts P_o; static FILE *P_log; static SRWLOCK P_lk = SRWLOCK_INIT;
static Stats P_tot; static long long P_b0, P_b1;

static long long fileSize(const char *p) { FILE *f = fopen(p, "rb"); if (!f) return -1; fseeko64(f, 0, SEEK_END); long long n = ftello64(f); fclose(f); return n; }
static void postOne(const char *in) {
  const char *b = in + strlen(in); while (b > in && b[-1] != '/' && b[-1] != '\\') b--;
  double t0 = now_sec();
  Str out, raw, red; str_init(&out); str_init(&raw); str_init(&red);
  str_addf(&out, "%s/%s", P_out, b); str_addf(&raw, "%s.raw", out.s); str_addf(&red, "%s.red", out.s);
  bool red1 = P_o.dedup || P_o.unread || P_o.unused || P_o.blocks; Stats st; memset(&st, 0, sizeof st);
  if (derivation_format(in) != 2) fatal("post: %s is not an ordered binary derivation", in);
  bool blocks = unpartition(in, raw.s);
  if (!blocks && !red1) { if (!CopyFileA(in, out.s, FALSE)) fatal("post: cannot copy %s", in); }
  else {
    if (red1) { reduce(blocks ? raw.s : in, red.s, P_o, &st); if (blocks) remove(raw.s); }
    derivation_partition(red1 ? red.s : raw.s, out.s);
  }
  long long s0 = fileSize(in), s1 = fileSize(out.s);
  AcquireSRWLockExclusive(&P_lk);
  P_b0 += s0; P_b1 += s1;
  long *x = (long *)&P_tot, *y = (long *)&st; for (size_t k = 0; k < sizeof st / sizeof(long); k++) x[k] += y[k];
  if (P_log) { fprintf(P_log, "%s\t%lld\t%lld\t%ld\t%ld\t%ld\t%ld\t%ld\t%ld\t%ld\t%ld\t%ld\t%.2f\n", b, s0, s1, st.terms, st.termsOut, st.facts, st.factsOut,
    st.same, st.flipped, st.unread, st.hypsDiffer, st.away, now_sec() - t0); fflush(P_log); }
  ReleaseSRWLockExclusive(&P_lk);
  str_free(&out); str_free(&raw); str_free(&red);
}
static DWORD WINAPI postProc(LPVOID arg) {
  (void)arg;
  for (;;) { long k = InterlockedIncrement(&P_next) - 1; if (k >= P_n) return 0; postOne(P_list[k]); }
}
int derivation_postMain(int argc, char **argv) {
  int jobs = 1;
  if (argc < 2) { fprintf(stderr, "expounder --post OUTDIR LIST [-j N] [-dedup] [-dedup-all] [-unread] [-unused] [-blocks] [-log FILE]\n"); return 2; }
  P_out = argv[0];
  for (int i = 2; i < argc; i++) {
    if (!strcmp(argv[i], "-dedup")) P_o.dedup = true;
    else if (!strcmp(argv[i], "-dedup-all")) P_o.dedup = P_o.across = true;
    else if (!strcmp(argv[i], "-unread")) P_o.unread = true;
    else if (!strcmp(argv[i], "-unused")) P_o.unused = true;
    else if (!strcmp(argv[i], "-blocks")) P_o.blocks = true;
    else if (!strcmp(argv[i], "-j") && i + 1 < argc) jobs = atoi(argv[++i]);
    else if (!strcmp(argv[i], "-log") && i + 1 < argc) { P_log = fopen(argv[++i], "w"); if (!P_log) fatal("post: cannot write %s", argv[i]); }
    else fatal("post: %s?", argv[i]);
  }
  if (jobs < 1 || jobs > 64) fatal("post: -j %d", jobs);
  char full[4096]; if (!GetFullPathNameA(P_out, sizeof full, full, NULL)) fatal("post: %s", P_out);
  FILE *l = fopen(argv[1], "r"); if (!l) fatal("post: cannot read %s", argv[1]);
  char line[4096]; int cap = 0;
  while (fgets(line, sizeof line, l)) {
    size_t n = strlen(line); while (n && (line[n - 1] == '\n' || line[n - 1] == '\r')) line[--n] = 0;
    if (!n) continue;
    /* never into the folder read */
    char fi[4096], *base; if (!GetFullPathNameA(line, sizeof fi, fi, &base) || !base) fatal("post: %s", line);
    base[-1] = 0; if (_stricmp(fi, full) == 0) fatal("post: %s is where the derivations are", P_out);
    if (P_n == cap) { cap = cap ? 2 * cap : 256; P_list = xrealloc(P_list, (size_t)cap * sizeof(char *)); }
    P_list[P_n++] = xstrdup(line);
  }
  fclose(l);
  if (P_log) fprintf(P_log, "derivation\tbytes\tbytes_out\tterms\tterms_out\tfacts\tfacts_out\tsame\tflipped\tunread\thyps_differ\tother_block\tseconds\n");
  double t0 = now_sec();
  HANDLE h[64];
  for (int k = 0; k < jobs; k++) { h[k] = CreateThread(NULL, 1 << 20, postProc, NULL, STACK_SIZE_PARAM_IS_A_RESERVATION, NULL); if (!h[k]) fatal("post: no thread"); }
  WaitForMultipleObjects((DWORD)jobs, h, TRUE, INFINITE);
  if (P_log) fclose(P_log);
  printf("%d derivations, %.1f s; %lld -> %lld bytes", P_n, now_sec() - t0, P_b0, P_b1);
  if (P_tot.facts > 0) printf("; terms %ld -> %ld, facts %ld -> %ld; stated before: %ld same way, %ld made sym, %ld resting on other variables, %ld in another block; %ld unread premises",
    P_tot.terms, P_tot.termsOut, P_tot.facts, P_tot.factsOut, P_tot.same, P_tot.flipped, P_tot.hypsDiffer, P_tot.away, P_tot.unread);
  printf("\n");
  return 0;
}
