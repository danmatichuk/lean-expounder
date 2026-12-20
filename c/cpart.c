/* A module's certificate partitioned for reading in pieces (MLCHECK_SCOPED=3).

   mlcheck writes a module's certificate in order, with one dedup for the whole file (each term
   and fact once) and the extents of its proof jobs recorded ((s off0 off1 t0 t1 f0 f1), then
   (sx first count) at the end). This pass rewrites it so that a reader can take the kept part
   and any of the blocks without the others:

     header, every rule's code, every level
     the kept part: terms 1..K, facts 1..FK, in the file's order, with every declaration
     block 0: terms K+1.., facts FK+1.., then (dv "name" v (roots)) of its theorem
     block 1: numbered from K+1, FK+1 again ...
     the table: (s off0 off1 K K+n FK FK+m) (so "name") for each block, then
     (sy <offset of the first> <how many>) of a fixed width

   An item (term or fact) is in a block if only that block's records use it and it was
   written by a proof job; anything the kept part uses (declarations' types, definitions'
   values, the main thread's records) or two blocks use is kept, with what it rests on.
   A theorem whose proof's root is in its block has its declaration in the kept part without
   value and roots, and the (dv ...) at its block's end gives them: a proof's value is needed
   by nothing after it (proof irrelevance), only its statement. */
#include "mlc.h"
#include "cfmt.h"
#include <windows.h>

#define UNSET (-2)
#define KEPT (-1)

typedef struct { void *p; size_t n, cap, sz; } Vec;
static void vinit(Vec *v, size_t sz) { v->p = NULL; v->n = v->cap = 0; v->sz = sz; }
static void *vpush(Vec *v) {
  if (v->n == v->cap) { v->cap = v->cap ? 2 * v->cap : 1024; v->p = xrealloc(v->p, v->cap * v->sz); }
  return (char *)v->p + v->sz * v->n++;
}
static void vfree(Vec *v) { free(v->p); v->p = NULL; v->n = v->cap = 0; }
#define VAT(v, T, i) (((T *)(v).p)[i])

/* a declaration's text: (d "name" kind (lps) ty [v] (roots) rest) */
typedef struct {
  const char *name; size_t nameLen;          /* with its quotes */
  const char *kind; size_t kindLen;
  const char *lps; size_t lpsLen;            /* with its parentheses */
  long ty; bool hasV; long v;
  int nroots; long roots[16]; bool rootRefl[16];
  const char *rest; size_t restLen;          /* up to (not with) the last parenthesis */
} Decl;
static const char *skipSp(const char *p, const char *e) { while (p < e && *p == ' ') p++; return p; }
static const char *quoted(const char *p, const char *e) {
  if (p >= e || *p != '"') return NULL;
  for (p++; p < e; p++) { if (*p == '\\') p++; else if (*p == '"') return p + 1; }
  return NULL;
}
static const char *listEnd(const char *p, const char *e) {
  if (p >= e || *p != '(') return NULL;
  int depth = 0;
  for (; p < e; p++) {
    if (*p == '"') { p = quoted(p, e); if (!p) return NULL; p--; continue; }
    if (*p == '(') depth++;
    else if (*p == ')' && --depth == 0) return p + 1;
  }
  return NULL;
}
static bool parseDecl(const char *s, size_t n, Decl *d) {
  const char *e = s + n, *p = s;
  if (n < 4 || memcmp(s, "(d ", 3) != 0 || e[-1] != ')') return false;
  e--;
  p = skipSp(p + 3, e);
  const char *q = quoted(p, e); if (!q) return false;
  d->name = p; d->nameLen = (size_t)(q - p); p = skipSp(q, e);
  d->kind = p; while (p < e && *p != ' ') p++; d->kindLen = (size_t)(p - d->kind); p = skipSp(p, e);
  q = listEnd(p, e); if (!q) return false;
  d->lps = p; d->lpsLen = (size_t)(q - p); p = skipSp(q, e);
  char *x; d->ty = strtol(p, &x, 10); if (x == p) return false; p = skipSp(x, e);
  d->hasV = false;
  if (p < e && *p != '(') { d->v = strtol(p, &x, 10); if (x == p) return false; d->hasV = true; p = skipSp(x, e); }
  q = listEnd(p, e); if (!q) return false;
  d->nroots = 0;
  for (const char *r = p + 1; ; ) {
    r = skipSp(r, q - 1);
    if (r >= q - 1) break;
    bool refl = *r == '=';
    if (refl) r++;
    long k = strtol(r, &x, 10); if (x == r) return false;
    if (d->nroots == 16) return false;
    d->roots[d->nroots] = k; d->rootRefl[d->nroots] = refl; d->nroots++;
    r = x;
  }
  p = skipSp(q, e);
  d->rest = p; d->restLen = (size_t)(e - p);
  return true;
}

/* references: id << 2 | fact << 1 | weak */
static uint32_t refEnc(long id, bool fact, bool weak) {
  if (id <= 0 || id >= (1L << 30)) fatal("cpart: a reference %ld", id);
  return (uint32_t)id << 2 | (fact ? 2u : 0u) | (weak ? 1u : 0u);
}
typedef struct { long long off0, off1; } Ext;

static void mbFree(MBuf *m) {
  extern size_t g_mbuf_bytes;
  if (!m->base) return;
  VirtualFree(m->base, 0, MEM_RELEASE);
  ATOMIC_SUB(g_mbuf_bytes, m->commit); g_my_bytes -= (long)m->commit;
  m->base = NULL; m->len = m->commit = 0;
}

/* the blocks' extents from the table at the end; 0 if there is none */
static int readTable(FILE *f, long long size, Ext **out, long long *firstOut) {
  char tail[65]; long long at = size > 64 ? size - 64 : 0;
  fseeko64(f, at, SEEK_SET);
  size_t got = fread(tail, 1, (size_t)(size - at), f); tail[got] = 0;
  char *sx = NULL;
  for (size_t i = 0; i + 4 <= got; i++) if (memcmp(tail + i, "(sx ", 4) == 0) sx = tail + i;
  if (!sx) return 0;
  long long first; int count;
  if (sscanf(sx, "(sx %lld %d)", &first, &count) != 2) return 0;
  fseeko64(f, first, SEEK_SET);
  CR *cp = xcalloc(1, sizeof(CR));
  #define c (*cp)
  cr_init(&c, NULL); cr_seek(&c, f, (uint64_t)first);
  Ext *ex = xmalloc((size_t)(count + 1) * sizeof *ex); int n = 0;
  Rec r;
  while (cr_next(&c, &r))
    if (r.k == 'x' && r.slen > 3 && memcmp(r.s, "(s ", 3) == 0 && n < count) {
      long long a, b; if (sscanf(r.s, "(s %lld %lld", &a, &b) == 2) { ex[n].off0 = a; ex[n].off1 = b; n++; }
    }
  #undef c
  free(cp);
  if (n != count) fatal("cpart: the table of blocks (%d of %d)", n, count);
  *out = ex; *firstOut = first;
  return n;
}

static void putRefl(Str *b, bool refl, long x) { if (refl) str_addf(b, " =%ld", x); else str_addf(b, " %ld", x); }

/* in: the certificate as written; out: where the partitioned one goes (in is removed). A
   certificate without blocks is moved there as it is. Run on a thread of its own (cert.c): it
   uses only its arguments and what it allocates */
int cert_partition(const char *in, const char *path) {
  FILE *f = fopen(in, "rb");
  if (!f) fatal("cpart: cannot read %s", in);
  fseeko64(f, 0, SEEK_END); long long size = ftello64(f);
  Ext *ex = NULL; long long first = 0;
  int nb = readTable(f, size, &ex, &first);
  if (nb == 0) { fclose(f); if (!MoveFileExA(in, path, MOVEFILE_REPLACE_EXISTING)) fatal("cpart: cannot move %s", in); return 0; }

  /* pass 1: where each item is written, what uses it */
  Vec bT, bF, ent, refs, rstart, levels, dblock;
  vinit(&bT, sizeof(int32_t)); vinit(&bF, sizeof(int32_t)); vinit(&ent, sizeof(uint64_t));
  vinit(&refs, sizeof(uint32_t)); vinit(&rstart, sizeof(uint32_t)); vinit(&levels, sizeof(char *)); vinit(&dblock, sizeof(int32_t));
  *(int32_t *)vpush(&bT) = KEPT; *(int32_t *)vpush(&bF) = KEPT;   /* ids from 1 */
  CR *cp = xcalloc(1, sizeof(CR));
  #define c (*cp)
  cr_init(&c, NULL); fseeko64(f, 0, SEEK_SET); cr_seek(&c, f, 0);
  Rec r; long nt = 0, nf = 0; int bi = 0, unclaimed = -1;
  #define REF(id, fact, weak) (*(uint32_t *)vpush(&refs) = refEnc((id), (fact), (weak)))
  #define ENT(kind, id) do { if (refs.n >= 0xFFFFFFFFu) fatal("cpart: too many references"); \
      *(uint64_t *)vpush(&ent) = (uint64_t)(kind) << 40 | (uint64_t)(id); *(uint32_t *)vpush(&rstart) = (uint32_t)refs.n; } while (0)
  while (cr_next(&c, &r)) {
    long long pos = (long long)c.recOff;
    if (pos >= first) break;
    while (bi < nb && pos >= ex[bi].off1) { unclaimed = bi; bi++; }
    int cur = bi < nb && pos >= ex[bi].off0 ? bi : -1;
    if (cur >= 0) unclaimed = -1;
    switch (r.k) {
      case 'x':
        if (r.slen > 3 && memcmp(r.s, "(l ", 3) == 0) { *(char **)vpush(&levels) = xstrdup(r.s); break; }
        if (r.slen > 3 && memcmp(r.s, "(d ", 3) == 0) {
          if (cur >= 0) fatal("cpart: a declaration within a block");
          Decl d; if (!parseDecl(r.s, r.slen, &d)) fatal("cpart: a declaration: %.80s", r.s);
          bool thm = d.kindLen == 3 && memcmp(d.kind, "thm", 3) == 0;
          ENT(2, dblock.n);
          *(int32_t *)vpush(&dblock) = thm ? unclaimed : -1;
          unclaimed = -1;
          REF(d.ty, false, false);
          if (d.hasV) REF(d.v, false, thm);
          for (int k = 0; k < d.nroots; k++) REF(d.roots[k], !d.rootRefl[k], thm);
        }
        break;
      case 't':
        if (r.id != ++nt) fatal("cpart: term %ld after %ld", r.id, nt - 1);
        *(int32_t *)vpush(&bT) = cur < 0 ? KEPT : cur;
        ENT(0, nt);
        switch (r.tk) {
          case K_VAR: REF(r.a, false, false); if (r.hasB) REF(r.b, false, false); break;
          case K_APP: case K_LAM: case K_PI: case K_LET: REF(r.a, false, false); REF(r.b, false, false); break;
          case K_PROJ: REF(r.a, false, false); break;
          default: break;
        }
        break;
      case 'e': case 'y':
        if (r.id != ++nf) fatal("cpart: fact %ld after %ld", r.id, nf - 1);
        *(int32_t *)vpush(&bF) = cur < 0 ? KEPT : cur;
        ENT(1, nf);
        REF(r.lhs, false, false); REF(r.rhs, false, false);
        for (int k = 0; k < r.nls; k++) { if (r.ls[k] < 0) REF(-r.ls[k] - 1, false, false); else REF(r.ls[k], true, false); }
        for (int k = 0; k < r.naux; k++) REF(r.aux[k], false, false);
        break;
      default: break;
    }
  }
  *(uint32_t *)vpush(&rstart) = (uint32_t)refs.n;
  int nrules = c.nrules; char **rules = xmalloc((size_t)(nrules + 1) * sizeof(char *));
  for (int k = 0; k < nrules; k++) { if (!c.rules[k]) fatal("cpart: rule code %d not defined", k); rules[k] = (char *)c.rules[k]; }

  /* where each item goes: from the last record back, an item's place is that of its users
     joined (one block, else kept); unused, where it was written; the main thread's: kept */
  int32_t *locT = xmalloc((size_t)(nt + 1) * sizeof(int32_t)), *locF = xmalloc((size_t)(nf + 1) * sizeof(int32_t));
  for (long i = 0; i <= nt; i++) locT[i] = UNSET;
  for (long i = 0; i <= nf; i++) locF[i] = UNSET;
  #define JOIN(slot, l) do { int32_t *s_ = (slot); int32_t l_ = (l); *s_ = *s_ == UNSET ? l_ : *s_ == l_ ? l_ : KEPT; } while (0)
  for (size_t i = ent.n; i-- > 0; ) {
    uint64_t e = VAT(ent, uint64_t, i); int kind = (int)(e >> 40); long id = (long)(e & ((1ULL << 40) - 1));
    int32_t fin;
    if (kind == 0) { int32_t b = VAT(bT, int32_t, id); fin = b == KEPT ? KEPT : locT[id] == UNSET ? b : locT[id]; locT[id] = fin; }
    else if (kind == 1) { int32_t b = VAT(bF, int32_t, id); fin = b == KEPT ? KEPT : locF[id] == UNSET ? b : locF[id]; locF[id] = fin; }
    else fin = KEPT;
    int32_t D = kind == 2 ? VAT(dblock, int32_t, id) : -1;
    for (uint32_t k = VAT(rstart, uint32_t, i); k < VAT(rstart, uint32_t, i + 1); k++) {
      uint32_t x = VAT(refs, uint32_t, k);
      long rid = (long)(x >> 2); bool fact = x & 2, weak = x & 1;
      int32_t l = weak && D >= 0 ? D : fin;
      if (fact) { if (rid > nf) fatal("cpart: fact %ld of %ld", rid, nf); JOIN(&locF[rid], l); }
      else { if (rid > nt) fatal("cpart: term %ld of %ld", rid, nt); JOIN(&locT[rid], l); }
    }
  }
  vfree(&refs); vfree(&rstart); vfree(&ent);

  /* numbers: the kept part's from 1, a block's from K + 1 */
  long K = 0, FK = 0;
  for (long i = 1; i <= nt; i++) if (locT[i] == KEPT) K++;
  for (long i = 1; i <= nf; i++) if (locF[i] == KEPT) FK++;
  long *cntT = xcalloc((size_t)nb, sizeof(long)), *cntF = xcalloc((size_t)nb, sizeof(long));
  int32_t *newT = (int32_t *)bT.p, *newF = (int32_t *)bF.p;   /* the writing blocks no longer needed */
  { long k = 0; for (long i = 1; i <= nt; i++) newT[i] = locT[i] == KEPT ? (int32_t)++k : (int32_t)(K + ++cntT[locT[i]]); }
  { long k = 0; for (long i = 1; i <= nf; i++) newF[i] = locF[i] == KEPT ? (int32_t)++k : (int32_t)(FK + ++cntF[locF[i]]); }

  /* pass 2: the kept part to the new file, the blocks to memory until each is complete, then to
     a second file */
  Str pp; str_init(&pp); str_addf(&pp, "%s.part", path);
  Str bp; str_init(&bp); str_addf(&bp, "%s.blk", path);
  FILE *o = fopen(pp.s, "wb"), *ob = fopen(bp.s, "wb");
  if (!o || !ob) fatal("cpart: cannot write next to %s", path);
  setvbuf(o, NULL, _IOFBF, 1 << 20); setvbuf(ob, NULL, _IOFBF, 1 << 20);
  CW kw; memset(&kw, 0, sizeof kw); cw_init_seq(&kw, o, 0, 0);
  for (int k = 0; k < nrules; k++) cw_known_rule(&kw, k, rules[k]);
  cw_redefine(&kw, 0);
  for (size_t i = 0; i < levels.n; i++) {
    Rec x; memset(&x, 0, sizeof x); x.k = 'x'; x.s = VAT(levels, char *, i); x.slen = strlen(x.s); cw_rec(&kw, &x);
    free(VAT(levels, char *, i));
  }
  vfree(&levels);
  CW *bw = xcalloc((size_t)nb, sizeof(CW)); MBuf *bm = xcalloc((size_t)nb, sizeof(MBuf));
  char **owner = xcalloc((size_t)nb, sizeof(char *));
  long long *boff0 = xcalloc((size_t)nb, sizeof(long long)), *boff1 = xcalloc((size_t)nb, sizeof(long long));
  int flushed = 0;
  size_t reserve = (size_t)size + ((size_t)64 << 20);
  #define WR(l) ((l) == KEPT ? &kw : blockW(l))
  CW *blockW(int b) {
    if (!bm[b].base) {
      mb_init(&bm[b], reserve);
      cw_init_seq(&bw[b], NULL, K, FK); bw[b].mb = &bm[b];
      for (int k = 0; k < nrules; k++) cw_known_rule(&bw[b], k, rules[k]);
    }
    return &bw[b];
  }
  void flushTo(int upto) {
    for (; flushed < upto; flushed++) {
      int b = flushed;
      boff0[b] = ftello64(ob);
      if (bm[b].base) { fwrite(bm[b].base, 1, bm[b].len, ob); mbFree(&bm[b]); cw_reset_rules(&bw[b]); }
      boff1[b] = ftello64(ob);
    }
  }
  cr_init(&c, NULL); fseeko64(f, 0, SEEK_SET); cr_seek(&c, f, 0);
  bi = 0; unclaimed = -1;
  long *ls = NULL, *aux = NULL; int lcap = 0, acap = 0;
  int dno = 0;
  while (cr_next(&c, &r)) {
    long long pos = (long long)c.recOff;
    if (pos >= first) break;
    while (bi < nb && pos >= ex[bi].off1) { unclaimed = bi; bi++; }
    int cur = bi < nb && pos >= ex[bi].off0 ? bi : -1;
    if (cur >= 0) { unclaimed = -1; flushTo(cur); }
    switch (r.k) {
      case 'x': {
        if (r.slen > 3 && (memcmp(r.s, "(l ", 3) == 0 || memcmp(r.s, "(s ", 3) == 0 || memcmp(r.s, "(sx ", 4) == 0)) break;
        if (r.slen > 3 && memcmp(r.s, "(d ", 3) == 0) {
          Decl d; parseDecl(r.s, r.slen, &d);
          int D = dno < (int)dblock.n ? VAT(dblock, int32_t, dno) : -1; dno++;
          bool split = false;
          if (D >= 0) {
            if (d.hasV && locT[d.v] == D) split = true;
            for (int k = 0; k < d.nroots; k++) if ((d.rootRefl[k] ? locT[d.roots[k]] : locF[d.roots[k]]) == D) split = true;
          }
          Str b; str_init(&b);
          str_add(&b, "(d "); str_addn(&b, d.name, d.nameLen); str_add(&b, " "); str_addn(&b, d.kind, d.kindLen);
          str_add(&b, " "); str_addn(&b, d.lps, d.lpsLen); str_addf(&b, " %ld", (long)newT[d.ty]);
          Str v; str_init(&v);
          if (d.hasV) str_addf(&v, " %ld", (long)newT[d.v]);
          str_add(&v, " (");
          for (int k = 0; k < d.nroots; k++) putRefl(&v, d.rootRefl[k], d.rootRefl[k] ? (long)newT[d.roots[k]] : (long)newF[d.roots[k]]);
          str_add(&v, ")");
          if (split) str_add(&b, " ()"); else str_addn(&b, v.s, v.n);
          if (d.restLen) { str_add(&b, " "); str_addn(&b, d.rest, d.restLen); }
          str_add(&b, ")");
          Rec x; memset(&x, 0, sizeof x); x.k = 'x'; x.s = b.s; x.slen = b.n; cw_rec(&kw, &x);
          if (split) {
            Str dv; str_init(&dv); str_add(&dv, "(dv "); str_addn(&dv, d.name, d.nameLen); str_addn(&dv, v.s, v.n); str_add(&dv, ")");
            Rec y; memset(&y, 0, sizeof y); y.k = 'x'; y.s = dv.s; y.slen = dv.n; cw_rec(blockW(D), &y);
            owner[D] = xmalloc(d.nameLen + 1); memcpy(owner[D], d.name, d.nameLen); owner[D][d.nameLen] = 0;
            str_free(&dv);
          }
          str_free(&b); str_free(&v);
          break;
        }
        Rec x = r; cw_rec(cur < 0 ? &kw : blockW(cur), &x);
        break;
      }
      case 't': {
        Rec m = r; int32_t l = locT[r.id]; m.id = newT[r.id];
        switch (r.tk) {
          case K_VAR: m.a = newT[r.a]; if (r.hasB) m.b = newT[r.b]; break;
          case K_APP: case K_LAM: case K_PI: case K_LET: m.a = newT[r.a]; m.b = newT[r.b]; break;
          case K_PROJ: m.a = newT[r.a]; break;
          default: break;
        }
        cw_rec(WR(l), &m);
        break;
      }
      case 'p': case 'q': { Rec m = r; m.id = newT[r.id]; cw_rec(WR(locT[r.id]), &m); break; }
      case 'e': case 'y': {
        Rec m = r; int32_t l = locF[r.id]; m.id = newF[r.id];
        if (r.nls > lcap) { lcap = r.nls + 64; ls = xrealloc(ls, (size_t)lcap * sizeof(long)); }
        if (r.naux > acap) { acap = r.naux + 64; aux = xrealloc(aux, (size_t)acap * sizeof(long)); }
        for (int k = 0; k < r.nls; k++) ls[k] = r.ls[k] < 0 ? -(long)newT[-r.ls[k] - 1] - 1 : (long)newF[r.ls[k]];
        for (int k = 0; k < r.naux; k++) aux[k] = newT[r.aux[k]];
        m.ls = ls; m.aux = aux; m.lhs = newT[r.lhs]; m.rhs = newT[r.rhs];
        cw_rec(WR(l), &m);
        break;
      }
      default: break;
    }
  }
  flushTo(nb);
  fclose(f);
  fclose(ob);
  /* the blocks after the kept part, then the table */
  long long base = ftello64(o);
  { FILE *in = fopen(bp.s, "rb"); if (!in) fatal("cpart: cannot read %s", bp.s);
    char *buf = xmalloc(1 << 22); size_t k;
    while ((k = fread(buf, 1, 1 << 22, in)) > 0) fwrite(buf, 1, k, o);
    free(buf); fclose(in); remove(bp.s); }
  long long tfirst = ftello64(o); int written = 0;
  for (int b = 0; b < nb; b++) {
    if (boff1[b] == boff0[b]) continue;
    Str s; str_init(&s);
    str_addf(&s, "(s %lld %lld %ld %ld %ld %ld)", base + boff0[b], base + boff1[b], K, K + cntT[b], FK, FK + cntF[b]);
    Rec x; memset(&x, 0, sizeof x); x.k = 'x'; x.s = s.s; x.slen = s.n; cw_rec(&kw, &x); str_free(&s);
    if (owner[b]) {
      Str t; str_init(&t); str_addf(&t, "(so %s)", owner[b]);
      Rec y; memset(&y, 0, sizeof y); y.k = 'x'; y.s = t.s; y.slen = t.n; cw_rec(&kw, &y); str_free(&t);
    } else {
      Rec y; memset(&y, 0, sizeof y); y.k = 'x'; y.s = "(so)"; y.slen = 4; cw_rec(&kw, &y);
    }
    written++;
  }
  { Str s; str_init(&s); str_addf(&s, "(sy %020lld %010d)", tfirst, written);
    Rec x; memset(&x, 0, sizeof x); x.k = 'x'; x.s = s.s; x.slen = s.n; cw_rec(&kw, &x); str_free(&s); }
  fclose(o);
  cw_reset_rules(&kw);
  if (!MoveFileExA(pp.s, path, MOVEFILE_REPLACE_EXISTING)) fatal("cpart: cannot replace %s", path);
  remove(in);
  long inB = 0; for (int b = 0; b < nb; b++) inB += cntT[b];
  if (getenv("MLCHECK_PART_VERBOSE"))
    printf("[part] %s: %d blocks; kept %ld terms %ld facts; in blocks %ld terms %ld facts\n", path, written, K, FK, inB, nf - FK);
  for (int b = 0; b < nb; b++) free(owner[b]);
  free(owner); free(boff0); free(boff1); free(bw); free(bm); free(cntT); free(cntF); free(locT); free(locF);
  free(ls); free(aux); free(rules); free(ex);
  vfree(&bT); vfree(&bF); vfree(&dblock);
  str_free(&pp); str_free(&bp);
  #undef c
  free(cp);
  return written;
}
