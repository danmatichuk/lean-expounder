/* Derivation records in two formats (binary; EXPOUND_DERIVATION_FORMAT=text for text).

   text: one record a line, as the readers have read them so far:
     (m "rule" version) (l id ...) (t id kind ...) (p id) (q id) (e|y id rule lhs rhs (prem..) (aux..) (nums..)) (d ...)
   (m ...), the rule for the levels, is the first record and nowhere else (docs/format.md; cr_next stops at another one).

   binary: the same records, smaller. v is a number in 7-bit groups, low first, the high bit set
   on all bytes but the last; z one with its sign in bit 0; s a string as v length, then bytes.
     0xFF "MLCB1"              a part's start: the deltas below start again from 0 (a
                               derivation may be parts appended to each other)
     0xFF "MLCB3"              a part's start, the records after it in order (below). MLCB2, before:
                               the same with nothing left out
     0x01 v code s name        a rule's code, for the facts after it in the file (codes are of the
                               whole file: an appended part goes on with the codes before it)
     0x02 s line               a record kept as its text line (levels and declarations: few)
     0x10+k z(id - previous term's id) ...   a term, k: 0 sort v level | 1 const s name v n, n x v
                               level | 2 var z index, z(id - type) | 3 the same, z(id - value)
                               | 4 app, 5 lam, 6 pi, 7 let: z(id - a) z(id - b) | 8 lit s digits
                               | 9 proj s name z index z(id - e)
     0x20 z(id - previous term's id)   p mark      0x21 the same, q mark
     0x30 (e) / 0x31 (y) z(id - previous fact's id) v rule v lhs z(rhs - lhs) v np np x z(id - prem)
                               v naux naux x z(aux - lhs) v nn nn x z num
   A term or fact at a known offset is read alone, its id known (the index): its references are
   relative to its own id, or to its lhs; only the first number is relative to the record before.

   In order (MLCB3, a derivation as written): the terms are numbered 1, 2, ... in the order of
   their records, the facts too (an appended part goes on from the numbers before it), and a
   record has no id: a term is the one after the term before, a fact the one after the fact
   before. References are to records before, so distances, v:
     0x10+k  0 sort v level | 1 const s name v n, n x v level | 2 var z index, v(id - type)
             | 3 the same, v(id - value) | 4..7 v(id - a) v(id - b) | 8 lit s digits
             | 9 proj s name z index v(id - e)
     0x20/0x21 v(last term's id - id)
     0x30/0x31 v rule v lhs z(rhs - lhs) v np np x v(id - prem) v naux naux x z(aux - lhs)
             v nn nn x z num
   A reader finds the n-th term or fact by one pass over the file (no index).

   Left out, as a reader has it without:
     - t == t (refl). Where it is a premise: v 0, then z(t - lhs), for a premise's distance
       (text, and as a declaration's root: =t)
     - a typing inferred from the structure (infer) is stated without the typings of subterms it
       rests on: for a subterm a reader takes the premise of it, if there is one, else the first
       fact y of it in the derivation, before the one being read, by a rule other than infer,
       inferu, conv and tyconv, else the subterm's own structure. inferu (no type stated) is written only
       where a premise is needed for that. */
#include "expounder.h"
#include "format.h"

/* ---------------- a worker's records in memory ---------------- */
#include <windows.h>
size_t g_mbuf_bytes = 0;
#define MB_STEP ((size_t)64 << 20)
void mb_init(MBuf *m, size_t reserve) {
  m->base = VirtualAlloc(NULL, reserve, MEM_RESERVE, PAGE_NOACCESS);
  if (!m->base) fatal("cannot reserve %zu bytes for a worker's records", reserve);
  m->len = 0; m->commit = 0; m->reserve = reserve;
}
static void mb_need(MBuf *m, size_t n) {
  if (m->len + n <= m->commit) return;
  size_t want = (m->len + n + MB_STEP - 1) / MB_STEP * MB_STEP;
  if (want > m->reserve) fatal("a worker's records past %zu bytes", m->reserve);
  if (!VirtualAlloc(m->base + m->commit, want - m->commit, MEM_COMMIT, PAGE_READWRITE)) fatal("cannot commit a worker's records");
  ATOMIC_ADD(g_mbuf_bytes, want - m->commit); g_my_bytes += (long)(want - m->commit);
  m->commit = want;
}
void mb_reset(MBuf *m) {
  m->len = 0;
  if (m->commit > MB_STEP) {
    VirtualFree(m->base + MB_STEP, m->commit - MB_STEP, MEM_DECOMMIT);
    ATOMIC_SUB(g_mbuf_bytes, m->commit - MB_STEP); g_my_bytes -= (long)(m->commit - MB_STEP);
    m->commit = MB_STEP;
  }
}
static inline void wb(CW *w, int b) {
  if (w->mb) { mb_need(w->mb, 1); w->mb->base[w->mb->len++] = (unsigned char)b; }
  else putc(b, w->f);
}
static void wbytes(CW *w, const void *p, size_t n) {
  if (w->mb) { mb_need(w->mb, n); memcpy(w->mb->base + w->mb->len, p, n); w->mb->len += n; }
  else fwrite(p, 1, n, w->f);
}

/* ---------------- writing ---------------- */
static void wv(CW *w, uint64_t x) { while (x >= 128) { wb(w, (int)(x | 128) & 255); x >>= 7; } wb(w, (int)x); }
static void wz(CW *w, int64_t x) { wv(w, x >= 0 ? (uint64_t)x << 1 : ((uint64_t)(-x) << 1) | 1); }
static void ws(CW *w, const char *s, size_t n) { wv(w, n); wbytes(w, s, n); }

void cw_init(CW *w, FILE *f, bool bin) {
  w->f = f; w->mb = NULL; w->bin = bin; w->seq = false; w->prevT = 0; w->prevF = 0;
  if (!w->rulesInit) { im_init(&w->ruleByPtr, 64); w->rulesInit = true; }
  if (f && bin) { wb(w, 0xFF); wbytes(w, "MLCB1", 5); }
}
/* a worker's records, binary with explicit ids, to m */
void cw_initMem(CW *w, MBuf *m) {
  w->f = NULL; w->mb = m; w->bin = true; w->seq = false; w->prevT = 0; w->prevF = 0;
  if (!w->rulesInit) { im_init(&w->ruleByPtr, 64); w->rulesInit = true; }
  wb(w, 0xFF); wbytes(w, "MLCB1", 5);
}
/* the final binary format, its numbers going on from terms and facts (an appended part) */
void cw_init_seq(CW *w, FILE *f, long terms, long facts) {
  w->f = f; w->mb = NULL; w->bin = true; w->seq = true; w->prevT = terms; w->prevF = facts;
  if (!w->rulesInit) { im_init(&w->ruleByPtr, 64); w->rulesInit = true; }
  if (f) { wb(w, 0xFF); wbytes(w, "MLCB3", 5); }
}
/* a new part (same file): deltas from 0 again, the rule codes kept */
void cw_part(CW *w) {
  if (w->seq) fatal("derivation: a part within an ordered derivation");
  w->prevT = 0; w->prevF = 0;
  if ((w->f || w->mb) && w->bin) { wb(w, 0xFF); wbytes(w, "MLCB1", 5); }
}
void cw_reset_rules(CW *w) {
  if (w->rulesInit) im_clear(&w->ruleByPtr);
  for (int i = 0; i < w->nrules; i++) free(w->rules[i]);
  w->nrules = 0;
}
/* a rule's code, defined in the file at its first use. By pointer first (the checker's rules are
   string constants), then by name */
static int ruleCode(CW *w, const char *rule) {
  uint64_t c;
  if (im_find(&w->ruleByPtr, (uint64_t)(uintptr_t)rule, &c)) return (int)c;
  int k = -1;
  for (int i = 0; i < w->nrules; i++) if (strcmp(w->rules[i], rule) == 0) { k = i; break; }
  if (k < 0) {
    if (w->nrules == w->caprules) { w->caprules = w->caprules ? 2 * w->caprules : 64; w->rules = xrealloc(w->rules, w->caprules * sizeof(char *)); }
    k = w->nrules++; w->rules[k] = xstrdup(rule);
    wb(w, 0x01); wv(w, (uint64_t)k); ws(w, rule, strlen(rule));
  }
  im_update(&w->ruleByPtr, (uint64_t)(uintptr_t)rule, (uint64_t)k);
  return k;
}
int cw_nrules(CW *w) { return w->nrules; }
/* the rules from code k0 on defined once more */
void cw_redefine(CW *w, int k0) {
  if ((!w->f && !w->mb) || !w->bin) return;
  for (int k = k0; k < w->nrules; k++) { wb(w, 0x01); wv(w, (uint64_t)k); ws(w, w->rules[k], strlen(w->rules[k])); }
}
/* a rule known from the file being extended (scan): its code taken */
void cw_known_rule(CW *w, int code, const char *name) {
  while (w->nrules <= code) {
    if (w->nrules == w->caprules) { w->caprules = w->caprules ? 2 * w->caprules : 64; w->rules = xrealloc(w->rules, w->caprules * sizeof(char *)); }
    w->rules[w->nrules++] = xstrdup("");
  }
  free(w->rules[code]); w->rules[code] = xstrdup(name);
}

static void qstr(FILE *f, const char *s, size_t n) {
  putc('"', f);
  for (size_t i = 0; i < n; i++) { if (s[i] == '"' || s[i] == '\\') putc('\\', f); putc(s[i], f); }
  putc('"', f);
}
static void tnum(FILE *f, long x) { if (x < 0) fprintf(f, "~%ld", -x); else fprintf(f, "%ld", x); }
static void tlist(FILE *f, const long *v, int n) {
  putc('(', f);
  for (int k = 0; k < n; k++) {
    if (k) putc(' ', f);
    if (v[k] < 0) fprintf(f, "=%ld", -v[k] - 1); else fprintf(f, "%ld", v[k]);   /* =t: t == t, left out */
  }
  putc(')', f);
}

void cw_rec(CW *w, const Rec *r) {
  FILE *f = w->f;
  if (!f && !w->mb) return;
  if (!w->bin) {
    switch (r->k) {
      case 'x': fwrite(r->s, 1, r->slen, f); putc('\n', f); return;
      case 'p': case 'q': fprintf(f, "(%c %ld)\n", r->k, r->id); return;
      case 'e': case 'y':
        fprintf(f, "(%c %ld %s %ld %ld ", r->k, r->id, r->rule, r->lhs, r->rhs);
        tlist(f, r->ls, r->nls); putc(' ', f); tlist(f, r->aux, r->naux); putc(' ', f);
        putc('(', f);
        for (int k = 0; k < r->nnums; k++) fprintf(f, k ? " %ld" : "%ld", r->nums[k]);
        fputs("))\n", f);
        return;
      case 't':
        fprintf(f, "(t %ld ", r->id);
        switch (r->tk) {
          case K_SORT: fprintf(f, "sort %ld", r->a); break;
          case K_CONST: fputs("const ", f); qstr(f, r->s, r->slen); putc(' ', f); tlist(f, r->ls, r->nls); break;
          case K_VAR: fputs("var ", f); tnum(f, r->x); fprintf(f, " %ld", r->a); if (r->hasB) fprintf(f, " %ld", r->b); break;
          case K_APP: fprintf(f, "app %ld %ld", r->a, r->b); break;
          case K_LAM: fprintf(f, "lam %ld %ld", r->a, r->b); break;
          case K_PI: fprintf(f, "pi %ld %ld", r->a, r->b); break;
          case K_LET: fprintf(f, "let %ld %ld", r->a, r->b); break;
          case K_LIT: fputs("lit ", f); fwrite(r->s, 1, r->slen, f); break;
          case K_PROJ: fputs("proj ", f); qstr(f, r->s, r->slen); fprintf(f, " %ld %ld", r->x, r->a); break;
        }
        fputs(")\n", f);
        return;
    }
    fatal("derivation: a record of kind %c", r->k);
  }
  if (w->seq) {
    switch (r->k) {
      case 'x': wb(w, 0x02); ws(w, r->s, r->slen); return;
      case 'p': case 'q': wb(w, r->k == 'p' ? 0x20 : 0x21); wv(w, (uint64_t)(w->prevT - r->id)); return;
      case 'e': case 'y': {
        if (r->id != w->prevF + 1) fatal("derivation: fact %ld written after %ld", r->id, w->prevF);
        int code = ruleCode(w, r->rule);
        wb(w, r->k == 'e' ? 0x30 : 0x31);
        w->prevF = r->id;
        wv(w, (uint64_t)code); wv(w, (uint64_t)r->lhs); wz(w, r->rhs - r->lhs);
        wv(w, (uint64_t)r->nls); for (int k = 0; k < r->nls; k++) {
          if (r->ls[k] < 0) { wb(w, 0); wz(w, (-r->ls[k] - 1) - r->lhs); }
          else if (r->ls[k] < 1 || r->ls[k] >= r->id) fatal("derivation: fact %ld rests on %ld", r->id, r->ls[k]);
          else wv(w, (uint64_t)(r->id - r->ls[k]));
        }
        wv(w, (uint64_t)r->naux); for (int k = 0; k < r->naux; k++) wz(w, r->aux[k] - r->lhs);
        wv(w, (uint64_t)r->nnums); for (int k = 0; k < r->nnums; k++) wz(w, r->nums[k]);
        return;
      }
      case 't': {
        if (r->id != w->prevT + 1) fatal("derivation: term %ld written after %ld", r->id, w->prevT);
        int tag = r->tk == K_VAR && r->hasB ? 3 : r->tk == K_VAR ? 2 : r->tk == K_SORT ? 0 : r->tk == K_CONST ? 1
                : r->tk == K_APP ? 4 : r->tk == K_LAM ? 5 : r->tk == K_PI ? 6 : r->tk == K_LET ? 7 : r->tk == K_LIT ? 8 : 9;
        wb(w, 0x10 + tag);
        w->prevT = r->id;
        switch (tag) {
          case 0: wv(w, (uint64_t)r->a); break;
          case 1: ws(w, r->s, r->slen); wv(w, (uint64_t)r->nls); for (int k = 0; k < r->nls; k++) wv(w, (uint64_t)r->ls[k]); break;
          case 2: wz(w, r->x); wv(w, (uint64_t)(r->id - r->a)); break;
          case 3: wz(w, r->x); wv(w, (uint64_t)(r->id - r->a)); wv(w, (uint64_t)(r->id - r->b)); break;
          case 4: case 5: case 6: case 7: wv(w, (uint64_t)(r->id - r->a)); wv(w, (uint64_t)(r->id - r->b)); break;
          case 8: ws(w, r->s, r->slen); break;
          case 9: ws(w, r->s, r->slen); wz(w, r->x); wv(w, (uint64_t)(r->id - r->a)); break;
        }
        return;
      }
    }
    fatal("derivation: a record of kind %c", r->k);
  }
  switch (r->k) {
    case 'x': wb(w, 0x02); ws(w, r->s, r->slen); return;
    case 'p': case 'q': wb(w, r->k == 'p' ? 0x20 : 0x21); wz(w, r->id - w->prevT); return;
    case 'e': case 'y': {
      int code = ruleCode(w, r->rule);
      wb(w, r->k == 'e' ? 0x30 : 0x31);
      wz(w, r->id - w->prevF); w->prevF = r->id;
      wv(w, (uint64_t)code); wv(w, (uint64_t)r->lhs); wz(w, r->rhs - r->lhs);
      wv(w, (uint64_t)r->nls); for (int k = 0; k < r->nls; k++) wz(w, r->id - r->ls[k]);
      wv(w, (uint64_t)r->naux); for (int k = 0; k < r->naux; k++) wz(w, r->aux[k] - r->lhs);
      wv(w, (uint64_t)r->nnums); for (int k = 0; k < r->nnums; k++) wz(w, r->nums[k]);
      return;
    }
    case 't': {
      int tag = r->tk == K_VAR && r->hasB ? 3 : r->tk == K_VAR ? 2 : r->tk == K_SORT ? 0 : r->tk == K_CONST ? 1
              : r->tk == K_APP ? 4 : r->tk == K_LAM ? 5 : r->tk == K_PI ? 6 : r->tk == K_LET ? 7 : r->tk == K_LIT ? 8 : 9;
      wb(w, 0x10 + tag);
      wz(w, r->id - w->prevT); w->prevT = r->id;
      switch (tag) {
        case 0: wv(w, (uint64_t)r->a); break;
        case 1: ws(w, r->s, r->slen); wv(w, (uint64_t)r->nls); for (int k = 0; k < r->nls; k++) wv(w, (uint64_t)r->ls[k]); break;
        case 2: wz(w, r->x); wz(w, r->id - r->a); break;
        case 3: wz(w, r->x); wz(w, r->id - r->a); wz(w, r->id - r->b); break;
        case 4: case 5: case 6: case 7: wz(w, r->id - r->a); wz(w, r->id - r->b); break;
        case 8: ws(w, r->s, r->slen); break;
        case 9: ws(w, r->s, r->slen); wz(w, r->x); wz(w, r->id - r->a); break;
      }
      return;
    }
  }
  fatal("derivation: a record of kind %c", r->k);
}

/* ---------------- reading (binary) ---------------- */
static int rb(CR *c) {
  if (c->pos == c->end) {
    if (!c->f || c->mem) return -1;
    size_t n = fread(c->buf, 1, sizeof c->buf, c->f);
    c->base += (uint64_t)(c->end - c->buf);   /* bytes consumed before this fill */
    c->pos = c->buf; c->end = c->buf + n;
    if (n == 0) return -1;
  }
  return *c->pos++;
}
static uint64_t rv(CR *c) {
  uint64_t x = 0; int sh = 0, b;
  do { b = rb(c); if (b < 0) fatal("derivation: a binary derivation cut short"); x |= (uint64_t)(b & 127) << sh; sh += 7; } while (b & 128);
  return x;
}
static int64_t rz(CR *c) { uint64_t x = rv(c); return x & 1 ? -(int64_t)(x >> 1) : (int64_t)(x >> 1); }
static char *rs(CR *c, size_t *len, int slot) {
  size_t n = (size_t)rv(c);
  if (n + 1 > c->scap[slot]) { c->scap[slot] = n + 1 + 64; c->sb[slot] = xrealloc(c->sb[slot], c->scap[slot]); }
  for (size_t i = 0; i < n; i++) { int b = rb(c); if (b < 0) fatal("derivation: a binary derivation cut short"); c->sb[slot][i] = (char)b; }
  c->sb[slot][n] = 0; *len = n; return c->sb[slot];
}
static long *rlist(CR *c, int slot, int n) {
  if (n > c->lcap[slot]) { c->lcap[slot] = n + 64; c->lb[slot] = xrealloc(c->lb[slot], c->lcap[slot] * sizeof(long)); }
  return c->lb[slot];
}

void cr_init(CR *c, FILE *f) {
  memset(c, 0, sizeof *c);
  c->f = f; c->pos = c->end = c->buf;
}
/* reading from off in f (the caller has sought there): the rule codes kept */
void cr_seek(CR *c, FILE *f, uint64_t off) { c->f = f; c->mem = NULL; c->pos = c->end = c->buf; c->base = off; }
/* the offset in the file of the next byte to read */
uint64_t cr_offset(const CR *c) { return c->mem ? (uint64_t)(c->pos - c->mem) : c->base + (uint64_t)(c->pos - c->buf); }
/* reading a worker's records in memory from off (the rule codes kept) */
void cr_seekMem(CR *c, const MBuf *m, uint64_t off) {
  c->f = NULL; c->mem = m->base; c->pos = (unsigned char *)m->base + off; c->end = (unsigned char *)m->base + m->len;
}

/* the next record into r (its strings and lists the reader's, until the next call); false at
   the end. Rule definitions are taken in and not returned; a part's start resets the deltas */
bool cr_next(CR *c, Rec *r) {
  for (;;) {
    c->recOff = cr_offset(c);
    int tag = rb(c);
    if (tag < 0) return false;
    memset(r, 0, sizeof *r);
    if (tag == 0xFF) {
      char m[5];
      for (int i = 0; i < 5; i++) { int b = rb(c); m[i] = (char)b; }
      if (memcmp(m, "MLCB2", 5) == 0 || memcmp(m, "MLCB3", 5) == 0) { c->seq = true; continue; }
      if (memcmp(m, "MLCB1", 5) != 0) fatal("derivation: not a binary derivation part");
      c->seq = false; c->prevT = 0; c->prevF = 0; continue;
    }
    if (tag == 0x01) {
      int code = (int)rv(c); size_t n; char *s = rs(c, &n, 0);
      while (c->nrules <= code) {
        if (c->nrules == c->caprules) { c->caprules = c->caprules ? 2 * c->caprules : 64; c->rules = xrealloc(c->rules, c->caprules * sizeof(char *)); }
        c->rules[c->nrules++] = NULL;
      }
      /* interned: a rule's name keeps its pointer (a writer looks codes up by pointer first; a
         freed name's address reused for another rule took that one's code) */
      c->rules[code] = (char *)name_str(name_intern(s));
      c->newRule = code;
      if (c->wantRules) { r->k = 'r'; r->x = code; r->rule = c->rules[code]; return true; }
      continue;
    }
    if (tag == 0x02) {
      r->k = 'x'; r->s = rs(c, &r->slen, 0);
      if (mode_isEntry(r->s, r->slen) && c->recOff != 6) fatal("derivation: %s at %llu, which only a derivation's first record can say", r->s, (unsigned long long)c->recOff);
      return true;
    }
    if (c->seq) {
      if (tag == 0x20 || tag == 0x21) { r->k = tag == 0x20 ? 'p' : 'q'; r->id = c->prevT - (long)rv(c); return true; }
      if (tag == 0x30 || tag == 0x31) {
        r->k = tag == 0x30 ? 'e' : 'y';
        r->id = ++c->prevF;
        int code = (int)rv(c);
        if (code >= c->nrules || !c->rules[code]) fatal("derivation: rule %d not defined", code);
        r->rule = c->rules[code];
        r->lhs = (long)rv(c); r->rhs = r->lhs + (long)rz(c);
        r->nls = (int)rv(c); r->ls = rlist(c, 0, r->nls); for (int k = 0; k < r->nls; k++) {
          long d = (long)rv(c);
          ((long *)r->ls)[k] = d == 0 ? -(r->lhs + (long)rz(c)) - 1 : r->id - d;
        }
        r->naux = (int)rv(c); r->aux = rlist(c, 1, r->naux); for (int k = 0; k < r->naux; k++) ((long *)r->aux)[k] = r->lhs + (long)rz(c);
        r->nnums = (int)rv(c); r->nums = rlist(c, 2, r->nnums); for (int k = 0; k < r->nnums; k++) ((long *)r->nums)[k] = (long)rz(c);
        return true;
      }
      if (tag >= 0x10 && tag <= 0x19) {
        r->k = 't';
        r->id = ++c->prevT;
        switch (tag - 0x10) {
          case 0: r->tk = K_SORT; r->a = (long)rv(c); break;
          case 1: r->tk = K_CONST; r->s = rs(c, &r->slen, 0); r->nls = (int)rv(c); r->ls = rlist(c, 0, r->nls);
                  for (int k = 0; k < r->nls; k++) ((long *)r->ls)[k] = (long)rv(c); break;
          case 2: r->tk = K_VAR; r->x = (long)rz(c); r->a = r->id - (long)rv(c); break;
          case 3: r->tk = K_VAR; r->x = (long)rz(c); r->a = r->id - (long)rv(c); r->b = r->id - (long)rv(c); r->hasB = true; break;
          case 4: case 5: case 6: case 7:
            r->tk = (tag - 0x10) == 4 ? K_APP : (tag - 0x10) == 5 ? K_LAM : (tag - 0x10) == 6 ? K_PI : K_LET;
            r->a = r->id - (long)rv(c); r->b = r->id - (long)rv(c); break;
          case 8: r->tk = K_LIT; r->s = rs(c, &r->slen, 0); break;
          case 9: r->tk = K_PROJ; r->s = rs(c, &r->slen, 0); r->x = (long)rz(c); r->a = r->id - (long)rv(c); break;
        }
        return true;
      }
      fatal("derivation: an unknown record (byte %d at %llu)", tag, (unsigned long long)c->recOff);
    }
    if (tag == 0x20 || tag == 0x21) { r->k = tag == 0x20 ? 'p' : 'q'; r->id = c->prevT + (long)rz(c); return true; }
    if (tag == 0x30 || tag == 0x31) {
      r->k = tag == 0x30 ? 'e' : 'y';
      r->id = c->prevF + (long)rz(c); c->prevF = r->id;
      int code = (int)rv(c);
      if (code >= c->nrules || !c->rules[code]) fatal("derivation: rule %d not defined", code);
      r->rule = c->rules[code];
      r->lhs = (long)rv(c); r->rhs = r->lhs + (long)rz(c);
      r->nls = (int)rv(c); r->ls = rlist(c, 0, r->nls); for (int k = 0; k < r->nls; k++) ((long *)r->ls)[k] = r->id - (long)rz(c);
      r->naux = (int)rv(c); r->aux = rlist(c, 1, r->naux); for (int k = 0; k < r->naux; k++) ((long *)r->aux)[k] = r->lhs + (long)rz(c);
      r->nnums = (int)rv(c); r->nums = rlist(c, 2, r->nnums); for (int k = 0; k < r->nnums; k++) ((long *)r->nums)[k] = (long)rz(c);
      return true;
    }
    if (tag >= 0x10 && tag <= 0x19) {
      r->k = 't';
      r->id = c->prevT + (long)rz(c); c->prevT = r->id;
      switch (tag - 0x10) {
        case 0: r->tk = K_SORT; r->a = (long)rv(c); break;
        case 1: r->tk = K_CONST; r->s = rs(c, &r->slen, 0); r->nls = (int)rv(c); r->ls = rlist(c, 0, r->nls);
                for (int k = 0; k < r->nls; k++) ((long *)r->ls)[k] = (long)rv(c); break;
        case 2: r->tk = K_VAR; r->x = (long)rz(c); r->a = r->id - (long)rz(c); break;
        case 3: r->tk = K_VAR; r->x = (long)rz(c); r->a = r->id - (long)rz(c); r->b = r->id - (long)rz(c); r->hasB = true; break;
        case 4: case 5: case 6: case 7:
          r->tk = (tag - 0x10) == 4 ? K_APP : (tag - 0x10) == 5 ? K_LAM : (tag - 0x10) == 6 ? K_PI : K_LET;
          r->a = r->id - (long)rz(c); r->b = r->id - (long)rz(c); break;
        case 8: r->tk = K_LIT; r->s = rs(c, &r->slen, 0); break;
        case 9: r->tk = K_PROJ; r->s = rs(c, &r->slen, 0); r->x = (long)rz(c); r->a = r->id - (long)rz(c); break;
      }
      return true;
    }
    fatal("derivation: an unknown record (byte %d at %llu)", tag, (unsigned long long)c->recOff);
  }
}

/* is the file a binary derivation (its first byte)? */
bool derivation_is_binary(const char *path) {
  FILE *f = fopen(path, "rb");
  if (!f) return false;
  int b = getc(f); fclose(f);
  return b == 0xFF;
}

/* 0: text, 1: binary with ids (a worker's), 2: binary in order (no index needed) */
int derivation_format(const char *path) {
  FILE *f = fopen(path, "rb");
  if (!f) return 0;
  unsigned char m[6] = {0};
  size_t n = fread(m, 1, 6, f); fclose(f);
  if (n < 6 || m[0] != 0xFF) return 0;
  return memcmp(m + 1, "MLCB2", 5) == 0 || memcmp(m + 1, "MLCB3", 5) == 0 ? 2 : 1;
}

/* expounder --text x.deriv: the binary derivation as text, to stdout (or the file given) */
int derivation_to_text(const char *path, const char *outPath) {
  FILE *in = fopen(path, "rb");
  if (!in) { fprintf(stderr, "expounder --text: cannot read %s\n", path); return 2; }
  FILE *o = outPath ? fopen(outPath, "w") : stdout;   /* text mode: CRLF lines, as a text derivation */
  if (!o) { fprintf(stderr, "expounder --text: cannot write %s\n", outPath); return 2; }
  setvbuf(o, NULL, _IOFBF, 1 << 20);
  static CR c; cr_init(&c, in);
  CW w; memset(&w, 0, sizeof w); cw_init(&w, o, false);
  Rec r;
  while (cr_next(&c, &r)) cw_rec(&w, &r);
  fclose(in);
  if (outPath) fclose(o); else fflush(o);
  return 0;
}
