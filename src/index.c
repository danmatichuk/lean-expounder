/* The index of a derivation (expounder --index x.deriv writes x.deriv.idx): where each term and
   fact line starts, so that a reader (Semantic/sem_cert.ML) reads only the lines it needs, and
   what the reader needs of every fact without reading it (premises, rule, kind). Made from the
   finished file, after any appending: the offsets are those of the bytes as they are.

   Little-endian n32 numbers (a derivation is below 4 GB); v a variable-length number (7 bits a
   byte, low first, the high bit set on all bytes but the last), z one with its sign in bit 0:
     "MLCIDX04"                      magic, the format's version
     n32 size                        of the derivation, to tell a stale index
     n32 nT, nT x n32, nT x n32      the term ids in ascending order, then the offsets of their
                                     lines in the same order (a reader searches the ids)
     n32 nF, nF x n32, nF x n32      the same for the facts
     n32 nS, nS x n32                offsets of the level and declaration lines, in order
     n32 nP, nP x n32                the terms marked p, in order
     n32 nQ, nQ x n32                the terms marked q, in order
     n32 nR, nR x (n32 len, bytes)   the rule names
     n32 nFs, n32 bytes, then nFs x (z id - previous id, v 2 rule + eq, v lhs, v np,
                                     np x z id - premise)
                                     every fact, in the order of the file */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include "format.h"

typedef struct { uint64_t *a; size_t n, cap; } V64;
typedef struct { uint32_t *a; size_t n, cap; } V32;

static void *xre(void *p, size_t n) {
  void *q = realloc(p, n);
  if (!q && n) { fprintf(stderr, "expounder --index: out of memory\n"); exit(2); }
  return q;
}
typedef struct { unsigned char *a; size_t n, cap; } V8;
static void v8_push(V8 *v, unsigned char x) {
  if (v->n == v->cap) { v->cap = v->cap ? 2 * v->cap : 1 << 16; v->a = xre(v->a, v->cap); }
  v->a[v->n++] = x;
}
static void vnum(V8 *v, uint64_t x) { while (x >= 128) { v8_push(v, (unsigned char)(x | 128)); x >>= 7; } v8_push(v, (unsigned char)x); }
static void znum(V8 *v, int64_t x) { vnum(v, x >= 0 ? (uint64_t)x << 1 : ((uint64_t)(-x) << 1) | 1); }
static void v64_set(V64 *v, size_t i, uint64_t x) {
  if (i >= v->cap) {
    size_t c = v->cap ? v->cap : 1024; while (c <= i) c *= 2;
    v->a = xre(v->a, c * sizeof *v->a); memset(v->a + v->cap, 0, (c - v->cap) * sizeof *v->a); v->cap = c;
  }
  v->a[i] = x; if (i + 1 > v->n) v->n = i + 1;
}
static void v64_push(V64 *v, uint64_t x) { v64_set(v, v->n, x); }
static void v32_push(V32 *v, uint32_t x) {
  if (v->n == v->cap) { v->cap = v->cap ? 2 * v->cap : 1024; v->a = xre(v->a, v->cap * sizeof *v->a); }
  v->a[v->n++] = x;
}

static const char *idxPath;
static void bad(const char *msg, uint64_t off) {
  fprintf(stderr, "expounder --index %s: %s at byte %llu\n", idxPath, msg, (unsigned long long)off);
  exit(2);
}

/* a number at *p (a digit string), p past it and one blank */
static uint32_t num32(const char **p, uint64_t off) {
  const char *s = *p; uint64_t n = 0;
  if (*s < '0' || *s > '9') bad("number expected", off);
  while (*s >= '0' && *s <= '9') { n = n * 10 + (uint64_t)(*s - '0'); s++; if (n > UINT32_MAX) bad("number too large", off); }
  if (*s == ' ') s++;
  *p = s; return (uint32_t)n;
}

static char **rules; static size_t nRules, capRules;
static uint32_t rule_id(const char *s, size_t len) {
  for (size_t i = 0; i < nRules; i++) if (strlen(rules[i]) == len && memcmp(rules[i], s, len) == 0) return (uint32_t)i;
  if (nRules == capRules) { capRules = capRules ? 2 * capRules : 64; rules = xre(rules, capRules * sizeof *rules); }
  char *r = xre(NULL, len + 1); memcpy(r, s, len); r[len] = 0; rules[nRules] = r;
  return (uint32_t)nRules++;
}

static V64 terms, facts, small; static V32 pm, qm; static V8 fs; static size_t nFs; static int64_t prevId;

static void line(const char *l, size_t len, uint64_t off) {
  if (len < 3 || l[0] != '(') return;
  const char *p = l + 3;
  if (l[2] != ' ') return;
  switch (l[1]) {
    case 't': v64_set(&terms, num32(&p, off), off + 1); break;
    case 'l': case 'd': v64_push(&small, off); break;
    case 'p': v32_push(&pm, num32(&p, off)); break;
    case 'q': v32_push(&qm, num32(&p, off)); break;
    case 'e': case 'y': {
      uint32_t id = num32(&p, off);
      v64_set(&facts, id, off + 1);
      const char *r = p; while (*p && *p != ' ') p++;
      uint32_t rule = rule_id(r, (size_t)(p - r));
      if (*p == ' ') p++;
      uint32_t lhs = num32(&p, off); (void)num32(&p, off);
      if (*p != '(') bad("premises expected", off);
      p++;
      static uint32_t *prem; static size_t capPrem; uint32_t np = 0;
      while (*p != ')') {
        if (np == capPrem) { capPrem = capPrem ? 2 * capPrem : 4096; prem = xre(prem, capPrem * sizeof *prem); }
        prem[np++] = num32(&p, off);
      }
      znum(&fs, (int64_t)id - prevId); prevId = id;
      vnum(&fs, 2 * (uint64_t)rule + (l[1] == 'e')); vnum(&fs, lhs); vnum(&fs, np);
      for (uint32_t k = 0; k < np; k++) znum(&fs, (int64_t)id - prem[k]);
      nFs++;
      break;
    }
    default: break;
  }
}

static FILE *o;
static void w32(uint32_t x) { unsigned char b[4] = {x, x >> 8, x >> 16, x >> 24}; fwrite(b, 1, 4, o); }
static void wv64(const V64 *v) { if (v->n > UINT32_MAX) bad("too many entries", 0); w32((uint32_t)v->n); for (size_t i = 0; i < v->n; i++) w32((uint32_t)v->a[i]); }
/* an id table (by id, 1 + offset, 0 for none): the ids present in ascending order, then their
   offsets */
static void wsparse(const V64 *v) {
  size_t n = 0;
  for (size_t i = 0; i < v->n; i++) if (v->a[i]) n++;
  if (n > UINT32_MAX) bad("too many entries", 0);
  w32((uint32_t)n);
  for (size_t i = 0; i < v->n; i++) if (v->a[i]) w32((uint32_t)i);
  for (size_t i = 0; i < v->n; i++) if (v->a[i]) w32((uint32_t)(v->a[i] - 1));
}
static void wv32(const V32 *v) { w32((uint32_t)v->n); for (size_t i = 0; i < v->n; i++) w32(v->a[i]); }

static void w64(uint64_t x) { w32((uint32_t)x); w32((uint32_t)(x >> 32)); }
static void wsparse64(const V64 *v) {
  size_t n = 0;
  for (size_t i = 0; i < v->n; i++) if (v->a[i]) n++;
  if (n > UINT32_MAX) bad("too many entries", 0);
  w32((uint32_t)n);
  for (size_t i = 0; i < v->n; i++) if (v->a[i]) { if (i > UINT32_MAX) bad("an id too large", 0); w32((uint32_t)i); }
  for (size_t i = 0; i < v->n; i++) if (v->a[i]) w64(v->a[i] - 1);
}
/* a binary derivation's index, "MLCIDX05": as above, but the size and offsets n64 (low word
   first), and the rule names those of the codes in the file (name i: code i) */
static int index_binary(const char *derivation, const char *out, size_t plen) {
  FILE *in = fopen(derivation, "rb");
  if (!in) { fprintf(stderr, "expounder --index: cannot read %s\n", derivation); return 2; }
  static CR c; cr_init(&c, in); c.wantRules = true;
  Rec r;
  while (cr_next(&c, &r)) {
    uint64_t off = c.recOff;
    switch (r.k) {
      case 'r':
        while (nRules <= (size_t)r.x) {
          if (nRules == capRules) { capRules = capRules ? 2 * capRules : 64; rules = xre(rules, capRules * sizeof *rules); }
          rules[nRules++] = NULL;
        }
        if (rules[r.x] && strcmp(rules[r.x], r.rule) != 0) bad("a rule code given two names", off);
        if (!rules[r.x]) { size_t n = strlen(r.rule); rules[r.x] = xre(NULL, n + 1); memcpy(rules[r.x], r.rule, n + 1); }
        break;
      case 't': v64_set(&terms, (uint64_t)r.id, off + 1); break;
      case 'x': if (r.slen > 3 && r.s[0] == '(' && (r.s[1] == 'l' || r.s[1] == 'd') && r.s[2] == ' ') v64_push(&small, off); break;
      case 'p': v32_push(&pm, (uint32_t)r.id); break;
      case 'q': v32_push(&qm, (uint32_t)r.id); break;
      case 'e': case 'y': {
        v64_set(&facts, (uint64_t)r.id, off + 1);
        uint32_t rule = 0;
        for (size_t i = 0; i < nRules; i++) if (rules[i] && strcmp(rules[i], r.rule) == 0) { rule = (uint32_t)i; break; }
        znum(&fs, (int64_t)r.id - prevId); prevId = r.id;
        vnum(&fs, 2 * (uint64_t)rule + (r.k == 'e')); vnum(&fs, (uint64_t)r.lhs); vnum(&fs, (uint64_t)r.nls);
        for (int k = 0; k < r.nls; k++) znum(&fs, (int64_t)r.id - r.ls[k]);
        nFs++;
        break;
      }
    }
  }
  uint64_t size = cr_offset(&c);
  fclose(in);
  char *tmp = xre(NULL, plen + 9); memcpy(tmp, out, plen + 4); memcpy(tmp + plen + 4, ".tmp", 5);
  o = fopen(tmp, "wb");
  if (!o) { fprintf(stderr, "expounder --index: cannot write %s\n", tmp); return 2; }
  setvbuf(o, NULL, _IOFBF, 1 << 20);
  fwrite("MLCIDX05", 1, 8, o);
  w64(size);
  wsparse64(&terms); wsparse64(&facts);
  w32((uint32_t)small.n); for (size_t i = 0; i < small.n; i++) w64(small.a[i]);
  wv32(&pm); wv32(&qm);
  w32((uint32_t)nRules);
  for (size_t i = 0; i < nRules; i++) { const char *s = rules[i] ? rules[i] : ""; size_t n = strlen(s); w32((uint32_t)n); fwrite(s, 1, n, o); }
  w32((uint32_t)nFs); w32((uint32_t)fs.n); fwrite(fs.a, 1, fs.n, o);
  if (fclose(o) != 0) { fprintf(stderr, "expounder --index: cannot write %s\n", tmp); return 2; }
  remove(out);
  if (rename(tmp, out) != 0) { fprintf(stderr, "expounder --index: cannot rename %s\n", tmp); return 2; }
  printf("index: %s, %zu terms, %zu facts, %zu levels and declarations, %zu p, %zu q, %zu rules (binary)\n",
         out, terms.n, nFs, small.n, pm.n, qm.n, nRules);
  return 0;
}

int derivation_index(const char *derivation) {
  size_t plen = strlen(derivation);
  char *out = xre(NULL, plen + 5); memcpy(out, derivation, plen); memcpy(out + plen, ".idx", 5);
  idxPath = out;
  /* in order: a reader finds records by one pass, no index (one left from before is removed) */
  if (derivation_format(derivation) == 2) { remove(out); printf("index: %s needs none (binary, in order)\n", derivation); return 0; }
  if (derivation_is_binary(derivation)) return index_binary(derivation, out, plen);
  FILE *in = fopen(derivation, "rb");
  if (!in) { fprintf(stderr, "expounder --index: cannot read %s\n", derivation); return 2; }
  size_t cap = 1 << 24, have = 0; char *buf = xre(NULL, cap + 1);
  uint64_t base = 0;   /* offset of buf[0] in the file */
  for (;;) {
    size_t got = fread(buf + have, 1, cap - have, in);
    have += got;
    size_t start = 0;
    for (size_t i = 0; i < have; i++)
      if (buf[i] == '\n') {
        size_t end = i; if (end > start && buf[end - 1] == '\r') end--;
        buf[end] = 0; line(buf + start, end - start, base + start);
        start = i + 1;
      }
    if (got == 0) {
      if (start < have) { buf[have] = 0; line(buf + start, have - start, base + start); }
      base += have; break;
    }
    /* a line longer than the buffer: a larger buffer */
    if (start == 0 && have == cap) { cap *= 2; buf = xre(buf, cap + 1); continue; }
    memmove(buf, buf + start, have - start); have -= start; base += start;
  }
  fclose(in); free(buf);
  char *tmp = xre(NULL, plen + 9); memcpy(tmp, out, plen + 4); memcpy(tmp + plen + 4, ".tmp", 5);
  o = fopen(tmp, "wb");
  if (!o) { fprintf(stderr, "expounder --index: cannot write %s\n", tmp); return 2; }
  setvbuf(o, NULL, _IOFBF, 1 << 20);
  if (base >= UINT32_MAX) bad("a derivation of 4 GB or more", base);
  fwrite("MLCIDX04", 1, 8, o);
  w32((uint32_t)base);
  wsparse(&terms); wsparse(&facts); wv64(&small); wv32(&pm); wv32(&qm);
  w32((uint32_t)nRules);
  for (size_t i = 0; i < nRules; i++) { size_t n = strlen(rules[i]); w32((uint32_t)n); fwrite(rules[i], 1, n, o); }
  w32((uint32_t)nFs); w32((uint32_t)fs.n); fwrite(fs.a, 1, fs.n, o);
  if (fclose(o) != 0) { fprintf(stderr, "expounder --index: cannot write %s\n", tmp); return 2; }
  remove(out);
  if (rename(tmp, out) != 0) { fprintf(stderr, "expounder --index: cannot rename %s\n", tmp); return 2; }
  printf("index: %s, %zu terms, %zu facts, %zu levels and declarations, %zu p, %zu q, %zu rules\n",
         out, terms.n, nFs, small.n, pm.n, qm.n, nRules);
  return 0;
}
