/* The reader of Lean's own export: one JSON object a line, that numbers a name, a level or an expression, or is a
   declaration. Everything is kept in tables of numbers; no term is made here. */
#include <stdarg.h>
#include "ndjson.h"
#include "mode.h"

/* ---------------- a line as a tree ---------------- */
enum { J_OBJ, J_ARR, J_STR, J_NUM, J_TRUE, J_FALSE, J_NULL };
typedef struct { uint8_t t; bool esc; int first, next; const char *key; int nkey; const char *s; size_t n; uint64_t i; } J;
static J *js = NULL; static int njs = 0, capjs = 0;
static const char *p, *pend;
static long lineNo;
static const char *fileName;

_Noreturn static void bad(const char *fmt, ...) {
  char m[600], b[1200]; va_list ap; va_start(ap, fmt); vsnprintf(m, sizeof m, fmt, ap); va_end(ap);
  snprintf(b, sizeof b, "%.500s, line %ld: %s", fileName, lineNo, m);
  raise_fail(b);
}
static void sp(void) { while (p < pend && (*p == ' ' || *p == '\t' || *p == '\r' || *p == '\n')) p++; }
static int jnew(int t) {
  if (njs == capjs) { capjs = capjs ? 2 * capjs : 256; js = xrealloc(js, (size_t)capjs * sizeof(J)); }
  J *j = &js[njs]; memset(j, 0, sizeof *j); j->t = (uint8_t)t; j->first = j->next = -1; return njs++;
}
static void jstr(const char **s, size_t *n, bool *esc) {
  if (p >= pend || *p != '"') bad("a string expected");
  const char *st = ++p; *esc = false;
  while (p < pend && *p != '"') { if (*p == '\\') { *esc = true; p++; } p++; }
  if (p >= pend) bad("a string does not end");
  *s = st; *n = (size_t)(p - st); p++;
}
static int jvalue(int depth) {
  if (depth > 32) bad("nested too deeply");
  sp(); if (p >= pend) bad("the line ends too early");
  char c = *p;
  if (c == '{' || c == '[') {
    int r = jnew(c == '{' ? J_OBJ : J_ARR), last = -1; char e = c == '{' ? '}' : ']'; p++;
    sp(); if (p < pend && *p == e) { p++; return r; }
    for (;;) {
      const char *k = NULL; size_t nk = 0;
      if (c == '{') { bool esc; sp(); jstr(&k, &nk, &esc); sp(); if (p >= pend || *p != ':') bad("':' expected"); p++; }
      int v = jvalue(depth + 1); js[v].key = k; js[v].nkey = (int)nk;
      if (last < 0) js[r].first = v; else js[last].next = v;
      last = v; js[r].n++;
      sp(); if (p >= pend) bad("the line ends too early");
      if (*p == ',') { p++; continue; }
      if (*p == e) { p++; return r; }
      bad("',' or '%c' expected", e);
    }
  }
  if (c == '"') { const char *s; size_t n; bool esc; jstr(&s, &n, &esc); int r = jnew(J_STR); js[r].s = s; js[r].n = n; js[r].esc = esc; return r; }
  if (c >= '0' && c <= '9') {
    uint64_t v = 0; int r = jnew(J_NUM); js[r].s = p;
    for (; p < pend && *p >= '0' && *p <= '9'; p++) { if (v > (UINT64_MAX - 9) / 10) bad("number too large"); v = v * 10 + (uint64_t)(*p - '0'); }
    if (p < pend && (*p == '.' || *p == 'e' || *p == 'E')) bad("not a whole number");
    js[r].i = v; js[r].n = (size_t)(p - js[r].s); return r;
  }
  static const struct { const char *w; int t; } ws[] = {{"true", J_TRUE}, {"false", J_FALSE}, {"null", J_NULL}};
  for (int k = 0; k < 3; k++) { size_t l = strlen(ws[k].w); if ((size_t)(pend - p) >= l && memcmp(p, ws[k].w, l) == 0) { p += l; return jnew(ws[k].t); } }
  bad("unexpected character");
}
static int opt(int o, const char *k) {
  if (js[o].t != J_OBJ) bad("an object expected");
  int l = (int)strlen(k);
  for (int c = js[o].first; c >= 0; c = js[c].next) if (js[c].nkey == l && memcmp(js[c].key, k, (size_t)l) == 0) return c;
  return -1;
}
static int get(int o, const char *k) { int c = opt(o, k); if (c < 0) bad("no field \"%s\"", k); return c; }
static uint64_t num(int v) { if (js[v].t != J_NUM) bad("a number expected"); return js[v].i; }
static int small(int v) { uint64_t i = num(v); if (i > INT32_MAX) bad("number too large"); return (int)i; }
static bool boolean(int v) { if (js[v].t != J_TRUE && js[v].t != J_FALSE) bad("true or false expected"); return js[v].t == J_TRUE; }
static bool isS(int v, const char *s) { return js[v].t == J_STR && js[v].n == strlen(s) && memcmp(js[v].s, s, js[v].n) == 0; }

/* ---------------- tables ---------------- */
#define GROW(a, n, cap, first) do { if ((n) == (cap)) { (cap) = (cap) ? 2 * (cap) : (first); (a) = xrealloc((a), (size_t)(cap) * sizeof *(a)); } } while (0)
static uint32_t pos32(size_t n) { if (n >= UINT32_MAX) bad("too many entries"); return (uint32_t)n; }

/* numbers mostly come as 0, 1, 2...: those are their own positions, others are looked up */
static void idNew(NdIds *t, uint64_t id, size_t pos) {
  if (id < t->direct || im_find(&t->other, id, NULL)) bad("number %llu is used twice", (unsigned long long)id);
  if (id == t->direct && pos == id) t->direct++; else im_insert(&t->other, id, pos);
}
static uint32_t idGet(NdIds *t, uint64_t id, const char *what) {
  if (id < t->direct) return (uint32_t)id;
  uint64_t v; if (!im_find(&t->other, id, &v)) bad("%s %llu does not come before its use", what, (unsigned long long)id);
  return (uint32_t)v;
}
static uint32_t nameRef(Nd *d, int v) { return idGet(&d->nameIds, num(v), "name"); }
static uint32_t levelRef(Nd *d, int v) { return idGet(&d->levelIds, num(v), "level"); }
static uint32_t exprRef(Nd *d, int v) { return idGet(&d->exprIds, num(v), "expression"); }

static void putc_(Nd *d, char c) { GROW(d->text, d->ntext, d->captext, (size_t)1 << 20); d->text[d->ntext++] = c; }
static int hex4(const char *s, const char *e) {
  int v = 0; if (e - s < 4) bad("bad \\u in a string");
  for (int k = 0; k < 4; k++) { char c = s[k]; int h = c >= '0' && c <= '9' ? c - '0' : c >= 'a' && c <= 'f' ? c - 'a' + 10 : c >= 'A' && c <= 'F' ? c - 'A' + 10 : -1; if (h < 0) bad("bad \\u in a string"); v = 16 * v + h; }
  return v;
}
/* a string's text, decoded, at the end of text */
static void addText(Nd *d, int v, uint32_t *at, uint32_t *n) {
  if (js[v].t != J_STR) bad("a string expected");
  size_t st = d->ntext; const char *s = js[v].s, *e = s + js[v].n;
  if (!js[v].esc) { while (d->ntext + js[v].n > d->captext) { d->captext = d->captext ? 2 * d->captext : (size_t)1 << 20; d->text = xrealloc(d->text, d->captext); } memcpy(d->text + st, s, js[v].n); d->ntext += js[v].n; }
  else while (s < e) {
    if (*s != '\\') { putc_(d, *s++); continue; }
    char c = s[1]; s += 2;
    switch (c) {
      case 'n': putc_(d, '\n'); break; case 't': putc_(d, '\t'); break; case 'r': putc_(d, '\r'); break;
      case 'b': putc_(d, '\b'); break; case 'f': putc_(d, '\f'); break; case '"': case '\\': case '/': putc_(d, c); break;
      case 'u': {
        uint32_t u = (uint32_t)hex4(s, e); s += 4;
        if (u >= 0xD800 && u < 0xDC00) { if (e - s < 6 || s[0] != '\\' || s[1] != 'u') bad("half a character in a string"); uint32_t w = (uint32_t)hex4(s + 2, e); s += 6; if (w < 0xDC00 || w > 0xDFFF) bad("half a character in a string"); u = 0x10000 + ((u - 0xD800) << 10) + (w - 0xDC00); }
        else if (u >= 0xDC00 && u < 0xE000) bad("half a character in a string");
        if (u < 0x80) putc_(d, (char)u);
        else if (u < 0x800) { putc_(d, (char)(0xC0 | u >> 6)); putc_(d, (char)(0x80 | (u & 63))); }
        else if (u < 0x10000) { putc_(d, (char)(0xE0 | u >> 12)); putc_(d, (char)(0x80 | (u >> 6 & 63))); putc_(d, (char)(0x80 | (u & 63))); }
        else { putc_(d, (char)(0xF0 | u >> 18)); putc_(d, (char)(0x80 | (u >> 12 & 63))); putc_(d, (char)(0x80 | (u >> 6 & 63))); putc_(d, (char)(0x80 | (u & 63))); }
        break;
      }
      default: bad("unknown escape in a string");
    }
  }
  *n = pos32(d->ntext - st); *at = pos32(st);
}

/* ---------------- names ---------------- */
/* printed as Lean does without escaping: the components with dots between them */
static void nameText(Nd *d, uint32_t i, Str *b) {
  NdName *x = &d->names[i];
  if (x->pre) { nameText(d, x->pre, b); str_addn(b, ".", 1); }
  str_addn(b, d->text + x->s, x->n);
}
int nd_name(Nd *d, uint32_t i) {
  if (d->names[i].id < 0) { Str b; str_init(&b); nameText(d, i, &b); d->names[i].id = name_intern_n(b.s ? b.s : "", b.n); str_free(&b); }
  return d->names[i].id;
}
static bool sameName(Nd *d, uint32_t a, uint32_t b) {
  for (; a != b; a = d->names[a].pre, b = d->names[b].pre) {
    if (!a || !b) return false;
    NdName *x = &d->names[a], *y = &d->names[b];
    if (x->num != y->num || x->n != y->n || memcmp(d->text + x->s, d->text + y->s, x->n) != 0) return false;
  }
  return true;
}
int nd_constName(Nd *d, uint32_t i) {
  int c = nd_name(d, i); uint64_t o;
  if (!im_find(&d->owner, (uint64_t)c, &o)) im_insert(&d->owner, (uint64_t)c, i);
  else if (o != i && !sameName(d, (uint32_t)o, i)) { char m[600]; snprintf(m, sizeof m, "%.200s: two different names print as %.300s", d->path, name_str(c)); raise_fail(m); }
  return c;
}

/* ---------------- lines ---------------- */
static void nameLine(Nd *d, int o, int id) {
  NdName x; memset(&x, 0, sizeof x); x.id = -1; int v = opt(o, "str");
  if (v >= 0) { x.pre = nameRef(d, get(v, "pre")); addText(d, get(v, "str"), &x.s, &x.n); if (memchr(d->text + x.s, 0, x.n)) bad("a name with a zero character"); }
  else {
    v = get(o, "num"); x.pre = nameRef(d, get(v, "pre")); x.num = true; int i = get(v, "i"); num(i);
    x.s = pos32(d->ntext); x.n = (uint32_t)js[i].n; for (uint32_t k = 0; k < x.n; k++) putc_(d, js[i].s[k]);
  }
  GROW(d->names, d->nnames, d->capnames, 4096); idNew(&d->nameIds, num(id), d->nnames); pos32(d->nnames); d->names[d->nnames++] = x;
}
static void levelLine(Nd *d, int o, int id) {
  NdLevel x; memset(&x, 0, sizeof x); int v;
  if ((v = opt(o, "succ")) >= 0) { x.k = L_SUCC; x.a = levelRef(d, v); }
  else if ((v = opt(o, "param")) >= 0) { x.k = L_PARAM; x.a = nameRef(d, v); }
  else {
    v = opt(o, "max"); x.k = L_MAX; if (v < 0) { v = get(o, "imax"); x.k = L_IMAX; }
    if (js[v].t != J_ARR || js[v].n != 2) bad("two levels expected");
    x.a = levelRef(d, js[v].first); x.b = levelRef(d, js[js[v].first].next);
  }
  GROW(d->levels, d->nlevels, d->caplevels, 4096); idNew(&d->levelIds, num(id), d->nlevels); pos32(d->nlevels); d->levels[d->nlevels++] = x;
}
static void exprLine(Nd *d, int o, int id) {
  NdExpr x; memset(&x, 0, sizeof x); int v;
  if ((v = opt(o, "app")) >= 0) { x.k = NE_APP; x.a = exprRef(d, get(v, "fn")); x.b = exprRef(d, get(v, "arg")); }
  else if ((v = opt(o, "lam")) >= 0 || (v = opt(o, "forallE")) >= 0) { x.k = opt(o, "lam") >= 0 ? NE_LAM : NE_PI; x.a = exprRef(d, get(v, "type")); x.b = exprRef(d, get(v, "body")); }
  else if ((v = opt(o, "const")) >= 0) {
    x.k = NE_CONST; x.a = nameRef(d, get(v, "name")); int us = get(v, "us"); if (js[us].t != J_ARR) bad("a list expected");
    x.b = pos32(d->nus); x.c = pos32(js[us].n);
    for (int u = js[us].first; u >= 0; u = js[u].next) { uint32_t l = levelRef(d, u); GROW(d->us, d->nus, d->capus, 4096); d->us[d->nus++] = l; }
  }
  else if ((v = opt(o, "bvar")) >= 0) { x.k = NE_BVAR; x.a = (uint32_t)small(v); if (x.a == INT32_MAX) bad("number too large"); }
  else if ((v = opt(o, "sort")) >= 0) { x.k = NE_SORT; x.a = levelRef(d, v); }
  else if ((v = opt(o, "proj")) >= 0) { x.k = NE_PROJ; x.a = nameRef(d, get(v, "typeName")); x.b = (uint32_t)small(get(v, "idx")); x.c = exprRef(d, get(v, "struct")); }
  else if ((v = opt(o, "letE")) >= 0) { x.k = NE_LET; x.a = exprRef(d, get(v, "type")); x.b = exprRef(d, get(v, "value")); x.c = exprRef(d, get(v, "body")); }
  else if ((v = opt(o, "natVal")) >= 0) {
    x.k = NE_NAT; addText(d, v, &x.a, &x.b); if (x.b == 0) bad("a number expected");
    for (uint32_t k = 0; k < x.b; k++) if (d->text[x.a + k] < '0' || d->text[x.a + k] > '9') bad("a number expected");
  }
  else if ((v = opt(o, "strVal")) >= 0) { x.k = NE_STR; addText(d, v, &x.a, &x.b); }
  else if ((v = opt(o, "mdata")) >= 0) x = d->exprs[exprRef(d, get(v, "expr"))];
  else bad("an expression of a kind that this program does not know");
  GROW(d->exprs, d->nexprs, d->capexprs, 65536); idNew(&d->exprIds, num(id), d->nexprs); pos32(d->nexprs); d->exprs[d->nexprs++] = x;
}
static uint32_t *nameList(Nd *d, int v, int *n) {
  if (js[v].t != J_ARR) bad("a list expected");
  uint32_t *r = xmalloc((js[v].n ? js[v].n : 1) * sizeof *r); int k = 0;
  for (int c = js[v].first; c >= 0; c = js[c].next) r[k++] = nameRef(d, c);
  *n = k; return r;
}
static NdDecl *declNew(Nd *d, int kind, int o) {
  GROW(d->decls, d->ndecls, d->capdecls, 1024);
  NdDecl *x = &d->decls[d->ndecls++]; memset(x, 0, sizeof *x); x->kind = (uint8_t)kind;
  x->name = nameRef(d, get(o, "name")); x->type = exprRef(d, get(o, "type")); x->lps = nameList(d, get(o, "levelParams"), &x->nlps);
  int u = opt(o, "isUnsafe"); if (u >= 0 && boolean(u)) x->bad = "unsafe declaration";
  int s = opt(o, "safety"); if (s >= 0 && !isS(s, "safe")) x->bad = "unsafe or partial declaration";
  int c = nd_constName(d, x->name);
  if (im_find(&d->declOf, (uint64_t)c, NULL)) x->bad = "a declaration with this name came before"; else im_insert(&d->declOf, (uint64_t)c, (uint64_t)(d->ndecls - 1));
  return x;
}
static int listOf(int o, const char *k) { int v = get(o, k); if (js[v].t != J_ARR) bad("a list expected"); return js[v].first; }
static void declLine(Nd *d, int o) {
  int v; NdDecl *x;
  if ((v = opt(o, "thm")) >= 0) { x = declNew(d, ND_THM, v); x->value = exprRef(d, get(v, "value")); }
  else if ((v = opt(o, "def")) >= 0) {
    x = declNew(d, ND_DEF, v); x->value = exprRef(d, get(v, "value")); int h = get(v, "hints");
    x->hint = isS(h, "abbrev") ? -1 : isS(h, "opaque") ? -2 : small(get(h, "regular"));
  }
  else if ((v = opt(o, "opaque")) >= 0) { x = declNew(d, ND_OPAQUE, v); x->value = exprRef(d, get(v, "value")); }
  else if ((v = opt(o, "axiom")) >= 0) declNew(d, ND_AXIOM, v);
  else if ((v = opt(o, "quot")) >= 0) declNew(d, ND_QUOT, v);
  else if ((v = opt(o, "inductive")) >= 0) {
    for (int t = listOf(v, "types"); t >= 0; t = js[t].next) {
      x = declNew(d, ND_IND, t); x->np = small(get(t, "numParams")); x->ni = small(get(t, "numIndices")); x->flag = boolean(get(t, "isRec")); x->list = nameList(d, get(t, "ctors"), &x->nlist);
    }
    for (int t = listOf(v, "ctors"); t >= 0; t = js[t].next) {
      x = declNew(d, ND_CTOR, t); x->value = nameRef(d, get(t, "induct")); x->np = small(get(t, "numParams")); x->nf = small(get(t, "numFields"));
    }
    for (int t = listOf(v, "recs"); t >= 0; t = js[t].next) {
      x = declNew(d, ND_REC, t); x->np = small(get(t, "numParams")); x->ni = small(get(t, "numIndices")); x->nmot = small(get(t, "numMotives")); x->nmin = small(get(t, "numMinors")); x->flag = boolean(get(t, "k"));
      int rs = get(t, "rules"); if (js[rs].t != J_ARR) bad("a list expected");
      x->nlist = (int)js[rs].n; x->list = xmalloc((size_t)(3 * x->nlist + 1) * sizeof(uint32_t)); int k = 0;
      for (int r = js[rs].first; r >= 0; r = js[r].next) { x->list[k++] = nameRef(d, get(r, "ctor")); x->list[k++] = (uint32_t)small(get(r, "nfields")); x->list[k++] = exprRef(d, get(r, "rhs")); }
    }
  }
  else bad("a line of a kind that this program does not know");
}
static void metaLine(int m) {
  int f = opt(m, "format"); if (f < 0) bad("no format version");
  int v = get(f, "version"); if (js[v].t != J_STR || js[v].n < 4 || memcmp(js[v].s, "3.1.", 4) != 0) bad("format %.*s: this program reads 3.1 only", (int)js[v].n, js[v].s ? js[v].s : "");
}

/* ---------------- files ---------------- */
/* SHA-256 (FIPS 180-4) */
static struct { bool on; uint32_t h[8]; uint8_t b[64]; uint64_t n; } sha;
char nd_sha[65];
static void shaBlock(const uint8_t *q) {
  static const uint32_t K[64] = {
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3, 0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2 };
#define R(x, k) ((x) >> (k) | (x) << (32 - (k)))
  uint32_t w[64], v[8]; memcpy(v, sha.h, sizeof v);
  for (int k = 0; k < 16; k++) w[k] = (uint32_t)q[4 * k] << 24 | (uint32_t)q[4 * k + 1] << 16 | (uint32_t)q[4 * k + 2] << 8 | q[4 * k + 3];
  for (int k = 16; k < 64; k++) w[k] = w[k - 16] + (R(w[k - 15], 7) ^ R(w[k - 15], 18) ^ w[k - 15] >> 3) + w[k - 7] + (R(w[k - 2], 17) ^ R(w[k - 2], 19) ^ w[k - 2] >> 10);
  for (int k = 0; k < 64; k++) {
    uint32_t a = v[7] + (R(v[4], 6) ^ R(v[4], 11) ^ R(v[4], 25)) + ((v[4] & v[5]) ^ (~v[4] & v[6])) + K[k] + w[k];
    uint32_t b = (R(v[0], 2) ^ R(v[0], 13) ^ R(v[0], 22)) + ((v[0] & v[1]) ^ (v[0] & v[2]) ^ (v[1] & v[2]));
    memmove(v + 1, v, 7 * sizeof *v); v[4] += a; v[0] = a + b;
  }
#undef R
  for (int k = 0; k < 8; k++) sha.h[k] += v[k];
}
static void shaAdd(const void *s, size_t n) {
  const uint8_t *q = s; size_t at = sha.n & 63; sha.n += n;
  if (at) { size_t k = 64 - at < n ? 64 - at : n; memcpy(sha.b + at, q, k); q += k; n -= k; if (at + k < 64) return; shaBlock(sha.b); }
  for (; n >= 64; q += 64, n -= 64) shaBlock(q);
  memcpy(sha.b, q, n);
}
static void shaStart(void) { static const uint32_t h[8] = { 0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19 }; memcpy(sha.h, h, sizeof h); sha.n = 0; }
static void shaEnd(void) {
  uint64_t bits = sha.n * 8; uint8_t e[72] = { 0x80 }; size_t k = (sha.n & 63) < 56 ? 56 - (sha.n & 63) : 120 - (sha.n & 63);
  for (int j = 0; j < 8; j++) e[k + (size_t)j] = (uint8_t)(bits >> (56 - 8 * j));
  shaAdd(e, k + 8); for (int j = 0; j < 8; j++) snprintf(nd_sha + 8 * j, 9, "%08x", sha.h[j]);
}
static bool wantSha = false;
void nd_shaOn(void) { wantSha = true; }
bool nd_fileSha(const char *path, char out[65]) {
  FILE *in = fopen(path, "rb"); if (!in) return false;
  char keep[65]; memcpy(keep, nd_sha, sizeof keep);
  size_t cap = (size_t)1 << 20, r; char *b = xmalloc(cap); shaStart(); while ((r = fread(b, 1, cap, in)) > 0) shaAdd(b, r); shaEnd();
  bool ok = !ferror(in); fclose(in); free(b); memcpy(out, nd_sha, 65); memcpy(nd_sha, keep, sizeof keep); return ok;
}
/* fn on every line, the line in a buffer of its own */
static void eachLine(const char *path, void (*fn)(void *, const char *, size_t), void *arg) {
  FILE *in = fopen(path, "rb"); if (!in) { char m[600]; snprintf(m, sizeof m, "cannot read %.500s", path); raise_fail(m); }
  size_t cap = (size_t)1 << 22, n = 0; char *b = xmalloc(cap); bool end = false;
  Handler h;
  if (TRY(h)) {
    while (!end) {
      size_t r = fread(b + n, 1, cap - n, in); if (sha.on) shaAdd(b + n, r); n += r; end = r == 0;
      size_t at = 0;
      for (;;) {
        char *e = memchr(b + at, '\n', n - at);
        if (!e) { if (end && at < n) { lineNo++; fn(arg, b + at, n - at); at = n; } break; }
        lineNo++; fn(arg, b + at, (size_t)(e - (b + at))); at = (size_t)(e - b) + 1;
      }
      memmove(b, b + at, n - at); n -= at;
      if (n == cap) { cap *= 2; b = xrealloc(b, cap); }
    }
    if (ferror(in)) bad("reading failed");
    try_pop(&h);
  } else { fclose(in); rethrow(); }
  fclose(in); free(b);
}
static bool metaSeen;
static void exportLine(void *arg, const char *s, size_t n) {
  Nd *d = arg; p = s; pend = s + n; njs = 0;
  sp(); if (p >= pend) return;
  int o = jvalue(0); sp(); if (p < pend) bad("text after the end of the object");
  int id;
  if (!metaSeen) { id = opt(o, "meta"); if (id < 0) bad("not an export of Lean: no \"meta\" in the first line"); metaLine(id); metaSeen = true; return; }
  if ((id = opt(o, "ie")) >= 0) exprLine(d, o, id);
  else if ((id = opt(o, "in")) >= 0) nameLine(d, o, id);
  else if ((id = opt(o, "il")) >= 0) levelLine(d, o, id);
  else declLine(d, o);
}

static NdModule *modNew(Nd *d, const char *name, size_t n) {
  GROW(d->mods, d->nmods, d->capmods, 64); NdModule *m = &d->mods[d->nmods++]; memset(m, 0, sizeof *m);
  m->name = xmalloc(n + 1); memcpy(m->name, name, n); m->name[n] = 0; return m;
}
static void modAdd(NdModule *m, int k) { GROW(m->decls, m->n, m->cap, 16); m->decls[m->n++] = k; }
/* the module list: "module <name>", then a line for each of its declarations, a space before the name */
typedef struct { Nd *d; IMap of; } ModArg;
static void moduleLine(void *arg, const char *s, size_t n) {
  ModArg *a = arg; while (n && (s[n - 1] == '\r' || s[n - 1] == '\n')) n--;
  if (n == 0) return;
  if (n > 7 && memcmp(s, "module ", 7) == 0) { modNew(a->d, s + 7, n - 7); return; }
  if (s[0] != ' ' || a->d->nmods == 0) bad("\"module <name>\" or a space and a declaration's name expected");
  int c = name_intern_n(s + 1, n - 1);
  if (im_find(&a->of, (uint64_t)c, NULL)) bad("%s is listed twice", name_str(c));
  im_insert(&a->of, (uint64_t)c, (uint64_t)(a->d->nmods - 1));
}
static size_t exportLen(const char *path) {   /* of "<file>.ndjson" in path, 0: none */
  const char *h = strrchr(path, '#'); size_t n = strlen(path);
  if (n > 7 && strcmp(path + n - 7, ".ndjson") == 0) return n;
  if (h && h - path > 7 && memcmp(h - 7, ".ndjson", 7) == 0) return (size_t)(h - path);
  return 0;
}
bool nd_isPath(const char *path) { return exportLen(path) > 0; }

static void readModules(Nd *d) {
  size_t n = strlen(d->path); char *mp = xmalloc(n + 3); memcpy(mp, d->path, n - 7); strcpy(mp + n - 7, ".modules");
  FILE *t = fopen(mp, "rb");
  if (!t) {   /* none: the export is one module, of its own name */
    const char *b = d->path + n - 7, *e = b; while (b > d->path && b[-1] != '/' && b[-1] != '\\') b--;
    NdModule *m = modNew(d, b, (size_t)(e - b)); for (int k = 0; k < d->ndecls; k++) modAdd(m, k);
    free(mp); return;
  }
  fclose(t); fileName = mp; lineNo = 0;
  ModArg a; a.d = d; im_init(&a.of, 4096); eachLine(mp, moduleLine, &a);
  uint64_t last = 0;
  for (int k = 0; k < d->ndecls; k++) {
    NdDecl *x = &d->decls[k];
    /* a constructor or a recursor goes with its type, which is before it */
    if (x->kind != ND_CTOR && x->kind != ND_REC && !im_find(&a.of, (uint64_t)nd_constName(d, x->name), &last)) { char m[1000]; snprintf(m, sizeof m, "%.400s gives no module for %.400s", mp, name_str(nd_constName(d, x->name))); raise_fail(m); }
    modAdd(&d->mods[last], k);
  }
  im_free(&a.of); free(mp);
}

/* ---------------- the level file ---------------- */
static bool levelsSeen, levelsInput;   /* levelsInput: the file is that of EXPOUND_LEVELS_INPUT */
/* where a name's module and place are: "before" and "after" are looked up once all lines are read */
typedef struct { int decl; int at; bool before; int of; } LevPlace;   /* of: a module's name (interned), -1: none */
static struct { LevPlace *v; size_t n, cap; } lev;
typedef struct { int name, after; int at; } LevMod;                     /* names interned; at: the module of the export that it follows, -1: none */
static struct { LevMod *v; size_t n, cap; } levMod;
static int textName(Nd *d, int v) { uint32_t s, n; addText(d, v, &s, &n); return name_intern_n(d->text + s, n); }
static uint64_t lastOf(NdIds *t, size_t n) { if (t->direct != n) bad("the export's numbers are not consecutive: no level file can go with it"); return n - 1; }   /* before the file's own numbers */
/* the rule that the file's levels are for (mode.h) must be the run's; those before solving are Lean's. A file from before it said so, only with EXPOUND_MODE */
static void levelsRule(int v) {
  const Mode *m = levelsInput ? mode_lean() : mode_get(); int r = opt(v, "rule");
  if (r < 0) { if (mode_named()) return; bad("the level file does not say which rule its levels are for: name the mode with EXPOUND_MODE"); }
  int x = get(r, "name"); uint64_t ver = num(get(r, "version")); if (js[x].t != J_STR) bad("a string expected");
  if (js[x].n == strlen(m->rule) && memcmp(js[x].s, m->rule, js[x].n) == 0 && ver == (uint64_t)m->version) return;
  bad("the levels of this file are for the rule %.*s %llu, and %s %s %d", (int)(js[x].n < 100 ? js[x].n : 100), js[x].s, (unsigned long long)ver, levelsInput ? "those before solving must be for" : "this run has", m->rule, m->version);
}
static struct { int *v; size_t n, cap; } levWithout;
static void levelsLine(void *arg, const char *s, size_t n) {
  Nd *d = arg; p = s; pend = s + n; njs = 0;
  sp(); if (p >= pend) return;
  int o = jvalue(0); sp(); if (p < pend) bad("text after the end of the object");
  int v;
  if (!levelsSeen) {
    v = opt(o, "levels"); if (v < 0) bad("not a level file: no \"levels\" in the first line");
    uint64_t form = num(get(v, "format")); if (form != 1 && form != 2) bad("this program reads formats 1 and 2 of a level file only");
    int x = get(v, "export"); if (js[x].t != J_STR || js[x].n != 71 || memcmp(js[x].s, "sha256:", 7) != 0 || memcmp(js[x].s + 7, nd_sha, 64) != 0) bad("the level file was made from another export than %.300s (sha256:%s)", d->path, nd_sha);
    if (num(get(v, "in")) != lastOf(&d->nameIds, d->first[0]) || num(get(v, "il")) != lastOf(&d->levelIds, d->first[1]) || num(get(v, "ie")) != lastOf(&d->exprIds, d->first[2])) bad("the last numbers are not those of the export");
    int im = opt(v, "implementations"); if (im >= 0 && boolean(im) && !getenv("EXPOUND_IMPLEMENTATIONS")) bad("the level file was made for EXPOUND_IMPLEMENTATIONS=1");
    levelsRule(v); levelsSeen = true; return;
  }
  if ((v = opt(o, "ie")) >= 0) { exprLine(d, o, v); return; }
  if ((v = opt(o, "in")) >= 0) { nameLine(d, o, v); return; }
  if ((v = opt(o, "il")) >= 0) { levelLine(d, o, v); return; }
  if ((v = opt(o, "module")) >= 0) {
    LevMod m = { .name = textName(d, v), .after = textName(d, get(o, "after")), .at = -1 };
    GROW(levMod.v, levMod.n, levMod.cap, 64); levMod.v[levMod.n++] = m; return;
  }
  if ((v = opt(o, "without")) >= 0) {
    if (js[v].t != J_ARR) bad("a list expected");
    for (int k = js[v].first; k >= 0; k = js[k].next) { GROW(levWithout.v, levWithout.n, levWithout.cap, 64); levWithout.v[levWithout.n++] = nd_constName(d, nameRef(d, k)); }
    return;
  }
  int first = d->ndecls; declLine(d, o);
  int of = (v = opt(o, "of")) >= 0 ? textName(d, v) : -1;
  int b = opt(o, "before"), a = opt(o, "after"), at = -1;
  if ((b >= 0) + (a >= 0) + (of >= 0) > 1) bad("more than one of \"before\", \"after\" and \"of\"");
  if (b >= 0 || a >= 0) at = nd_constName(d, nameRef(d, b >= 0 ? b : a));
  for (int k = first; k < d->ndecls; k++) {
    NdDecl *x = &d->decls[k]; x->level = true;
    if (x->bad && strcmp(x->bad, "a declaration with this name came before") == 0) x->bad = NULL;
    GROW(lev.v, lev.n, lev.cap, 256); lev.v[lev.n++] = (LevPlace){ .decl = k, .at = at, .before = b >= 0, .of = of };
  }
}
static int levCmp(const void *a, const void *b) {   /* by the place, then as in the file */
  const LevPlace *x = a, *y = b; return x->at != y->at ? (x->at < y->at ? -1 : 1) : (x->decl > y->decl) - (x->decl < y->decl);
}
/* A new declaration goes before the first one of its module that uses it: the place that the file gives is among the declarations
   of the export, whose order can be another one than that of the modules the file was made from. A type keeps its constructors
   and recursors behind it. Else the order stays: only new declarations, and what they use, are taken forward. */
static struct { Nd *d; int old, n, *ds, *unit, *from, nunits; uint8_t *state; bool *hasNew; IMap at; uint32_t *seen, stamp; NdModule *out; } pl;
static void placeUnit(int u, bool pulled) {
  if (pl.state[u]) return;
  pl.state[u] = 1; pl.stamp++; Nd *d = pl.d;
  uint32_t *todo = NULL; size_t n = 0, cap = 0; int *uses = NULL; size_t nuses = 0, capuses = 0;
#define PL_ADD(e) do { uint32_t e_ = (e); if (pl.seen[e_] != pl.stamp) { pl.seen[e_] = pl.stamp; GROW(todo, n, cap, 64); todo[n++] = e_; } } while (0)
  for (int q = pl.from[u]; q < pl.from[u + 1]; q++) {
    NdDecl *x = &d->decls[pl.ds[q]]; if (x->bad) continue;
    PL_ADD(x->type); if (x->kind == ND_DEF || x->kind == ND_THM || x->kind == ND_OPAQUE) PL_ADD(x->value);
    if (x->kind == ND_REC) for (int k = 0; k < x->nlist; k++) PL_ADD(x->list[3 * k + 2]);
  }
  while (n) {
    NdExpr e = d->exprs[todo[--n]]; uint64_t v;
    switch (e.k) {
      case NE_CONST: if (im_find(&pl.at, (uint64_t)nd_constName(d, e.a), &v)) { GROW(uses, nuses, capuses, 16); uses[nuses++] = pl.unit[v]; } break;
      case NE_APP: case NE_LAM: case NE_PI: PL_ADD(e.a); PL_ADD(e.b); break;
      case NE_LET: PL_ADD(e.a); PL_ADD(e.b); PL_ADD(e.c); break;
      case NE_PROJ: PL_ADD(e.c); break;
      default: break;
    }
  }
#undef PL_ADD
  free(todo);
  /* those that come first in the module first */
  for (size_t i = 1; i < nuses; i++) { int v = uses[i]; size_t j = i; while (j && uses[j - 1] > v) { uses[j] = uses[j - 1]; j--; } uses[j] = v; }
  for (size_t i = 0; i < nuses; i++) if (pulled || pl.hasNew[u] || pl.hasNew[uses[i]]) placeUnit(uses[i], true);
  free(uses);
  for (int q = pl.from[u]; q < pl.from[u + 1]; q++) modAdd(pl.out, pl.ds[q]);
}
static void placeOpen(Nd *d, NdModule *x, int old) {
  if (!pl.seen) { pl.seen = xcalloc(d->nexprs, sizeof(uint32_t)); pl.stamp = 0; }
  pl.d = d; pl.old = old; pl.n = x->n; pl.ds = x->decls; pl.out = x; x->decls = NULL; x->n = x->cap = 0; pl.nunits = 0;
  pl.unit = xmalloc((size_t)pl.n * sizeof(int)); pl.from = xmalloc((size_t)(pl.n + 1) * sizeof(int)); pl.hasNew = xcalloc((size_t)pl.n, sizeof(bool)); pl.state = xcalloc((size_t)pl.n, 1); im_init(&pl.at, 256);
  for (int q = 0; q < pl.n; q++) {
    NdDecl *y = &d->decls[pl.ds[q]]; bool member = y->kind == ND_CTOR || y->kind == ND_REC;
    uint8_t before = q ? d->decls[pl.ds[q - 1]].kind : ND_AXIOM;
    bool same = q && (member ? before == ND_IND || before == ND_CTOR || before == ND_REC : y->kind == ND_IND && before == ND_IND);
    if (!same) pl.from[pl.nunits++] = q;
    pl.unit[q] = pl.nunits - 1; if (pl.ds[q] >= old) pl.hasNew[pl.nunits - 1] = true;
    int c = nd_constName(d, y->name); if (!im_find(&pl.at, (uint64_t)c, NULL)) im_insert(&pl.at, (uint64_t)c, (uint64_t)q);
  }
  pl.from[pl.nunits] = pl.n;
}
static void placeClose(void) {
  free(pl.ds); free(pl.unit); free(pl.from); free(pl.hasNew); free(pl.state); im_free(&pl.at);
}
static void placeNew(Nd *d, NdModule *x, int old) {
  bool some = false; for (int q = 0; q < x->n; q++) if (x->decls[q] >= old) some = true;
  if (!some) return;
  placeOpen(d, x, old); for (int u = 0; u < pl.nunits; u++) placeUnit(u, false);
  placeClose();
}
/* EXPOUND_SPLIT=<new module>=<module>:<name>,<name>...: these declarations and what they use of their module become a module of their
   own, right before it. For Isabelle, which proves Cardinal's theorem at two levels between two modules (Semantic/sem_card.ML). */
static void splitModule(Nd *d, const char *s) {
  const char *e = strchr(s, '='), *c = e ? strchr(e, ':') : NULL; if (!c || e == s) raise_fail("EXPOUND_SPLIT: <new module>=<module>:<name>,<name>...");
  char m[1000]; int at = -1;
  for (int k = 0; k < d->nmods; k++) { size_t n = strlen(d->mods[k].name); if (n == (size_t)(c - e - 1) && memcmp(d->mods[k].name, e + 1, n) == 0) at = k; if (n == (size_t)(e - s) && memcmp(d->mods[k].name, s, n) == 0) { snprintf(m, sizeof m, "EXPOUND_SPLIT: module %.500s is there already", d->mods[k].name); raise_fail(m); } }
  if (at < 0) { snprintf(m, sizeof m, "EXPOUND_SPLIT: the export has no module %.*s", (int)(c - e - 1 < 500 ? c - e - 1 : 500), e + 1); raise_fail(m); }
  modNew(d, s, (size_t)(e - s)); NdModule fresh = d->mods[d->nmods - 1]; NdModule *x = &d->mods[at];
  placeOpen(d, x, 0); pl.out = &fresh;
  for (const char *a = c + 1; ; ) {
    const char *b = strchr(a, ','); size_t n = b ? (size_t)(b - a) : strlen(a); uint64_t v;
    if (!im_find(&pl.at, (uint64_t)name_intern_n(a, n), &v)) { snprintf(m, sizeof m, "EXPOUND_SPLIT: %.400s has no declaration %.*s", x->name, (int)(n < 400 ? n : 400), a); raise_fail(m); }
    placeUnit(pl.unit[v], true); if (!b) break; a = b + 1;
  }
  for (int u = 0; u < pl.nunits; u++) if (!pl.state[u]) for (int q = pl.from[u]; q < pl.from[u + 1]; q++) modAdd(x, pl.ds[q]);
  placeClose(); free(pl.seen); pl.seen = NULL;
  memmove(&d->mods[at + 1], &d->mods[at], (size_t)(d->nmods - 1 - at) * sizeof *d->mods); d->mods[at] = fresh;
  printf("%s: %d declarations of %s in a module before it, %s\n", d->path, fresh.n, d->mods[at + 1].name, fresh.name);
}
static void readLevels(Nd *d, const char *path) {
  int old = d->ndecls; int *modOf = xmalloc((size_t)(old ? old : 1) * sizeof(int));
  for (int k = 0; k < d->nmods; k++) for (int q = 0; q < d->mods[k].n; q++) modOf[d->mods[k].decls[q]] = k;
  fileName = path; lineNo = 0; levelsSeen = false; lev.n = levMod.n = levWithout.n = 0;
  eachLine(path, levelsLine, d);
  if (!levelsSeen) bad("an empty file");
  size_t nnew = 0; int replaced = 0, oldMods = d->nmods; IMap done, before, after, mods; im_init(&done, 1024);
  /* the added modules, at first behind those of the export */
  im_init(&mods, 1024); for (int k = 0; k < oldMods; k++) im_update(&mods, (uint64_t)name_intern(d->mods[k].name), (uint64_t)k);
  for (size_t k = 0; k < levMod.n; k++) {
    LevMod *x = &levMod.v[k]; uint64_t at; const char *s = name_str(x->name);
    if (im_find(&mods, (uint64_t)x->name, NULL)) bad("module %s is there already", s);
    if (*name_str(x->after)) { if (!im_find(&mods, (uint64_t)x->after, &at) || at >= (uint64_t)oldMods) bad("module %s goes after %s, which is not in the export", s, name_str(x->after)); x->at = (int)at; }
    im_insert(&mods, (uint64_t)x->name, (uint64_t)d->nmods); modNew(d, s, strlen(s));
  }
  for (size_t k = 0; k < lev.n; k++) {
    NdDecl x = d->decls[lev.v[k].decl]; int c = nd_constName(d, x.name);
    if (im_find(&done, (uint64_t)c, NULL)) bad("two declarations of %s", name_str(c));
    im_insert(&done, (uint64_t)c, 1);
    uint64_t at; bool have = im_find(&d->declOf, (uint64_t)c, &at) && at < (uint64_t)old;
    if (!have) {
      Str b; str_init(&b); str_addf(&b, "Impl.%s", name_str(c)); int i = name_intern(b.s); str_free(&b);
      have = im_find(&d->declOf, (uint64_t)i, &at) && at < (uint64_t)old; if (have) im_update(&d->declOf, (uint64_t)c, at);
    }
    if (have) { d->decls[at] = x; replaced++; continue; }
    if (lev.v[k].of >= 0) {
      if (!im_find(&mods, (uint64_t)lev.v[k].of, &at)) bad("%s is of module %s, which neither file has", name_str(c), name_str(lev.v[k].of));
      lev.v[nnew] = lev.v[k]; lev.v[nnew++].at = (int)at; continue;
    }
    if (lev.v[k].at < 0) bad("%s is not in the export, and nothing says where it goes", name_str(c));
    if (!im_find(&d->declOf, (uint64_t)lev.v[k].at, &at) || at >= (uint64_t)old) {
      Str b; str_init(&b); str_addf(&b, "Impl.%s", name_str(lev.v[k].at)); int i = name_intern(b.s); str_free(&b);
      if (!im_find(&d->declOf, (uint64_t)i, &at) || at >= (uint64_t)old) bad("%s goes next to %s, which is not in the export", name_str(c), name_str(lev.v[k].at));
    }
    lev.v[nnew] = lev.v[k]; lev.v[nnew++].at = lev.v[k].before ? (int)at : modOf[at];
  }
  for (size_t k = 0; k < levWithout.n; k++) {   /* x and Impl.x: one declaration if the implementations are in place */
    int c = levWithout.v[k]; uint64_t at; bool any = false; if (im_find(&done, (uint64_t)c, NULL)) bad("%s is declared, and named as left out", name_str(c));
    Str b; str_init(&b); str_addf(&b, "Impl.%s", name_str(c)); int i = name_intern(b.s); str_free(&b);
    if (im_find(&d->declOf, (uint64_t)c, &at) && at < (uint64_t)old) any = d->decls[at].left = true;
    if (getenv("EXPOUND_IMPLEMENTATIONS") && im_find(&d->declOf, (uint64_t)i, &at) && at < (uint64_t)old) any = d->decls[at].left = true;
    if (!any) bad("%s is named as left out, and is not in the export", name_str(c));
  }
  /* the new ones, before their declarations and at the ends of their modules */
  if (nnew) qsort(lev.v, nnew, sizeof *lev.v, levCmp);
  im_init(&before, 256); im_init(&after, 256);
  for (size_t k = 0; k < nnew; k++) if (!im_find(lev.v[k].before ? &before : &after, (uint64_t)lev.v[k].at, NULL)) im_insert(lev.v[k].before ? &before : &after, (uint64_t)lev.v[k].at, k);
  if (nnew) for (int m = 0; m < d->nmods; m++) {
    NdModule *x = &d->mods[m]; int *ds = x->decls, n = x->n; uint64_t v; x->decls = NULL; x->n = x->cap = 0;
    for (int q = 0; q < n; q++) {
      if (im_find(&before, (uint64_t)ds[q], &v)) for (size_t k = v; k < nnew && lev.v[k].at == ds[q]; k++) if (lev.v[k].before) modAdd(x, lev.v[k].decl);
      modAdd(x, ds[q]);
    }
    if (im_find(&after, (uint64_t)m, &v)) for (size_t k = v; k < nnew && lev.v[k].at == m; k++) if (!lev.v[k].before) modAdd(x, lev.v[k].decl);
    free(ds); placeNew(d, x, old);
  }
  free(pl.seen); pl.seen = NULL;
  if (levMod.n) {   /* each added module after its own of the export, those after the same one as in the file */
    NdModule *ms = xmalloc((size_t)d->nmods * sizeof *ms); int n = 0; size_t *next = xmalloc((levMod.n + 1) * sizeof *next), *head = xmalloc((size_t)(oldMods + 1) * sizeof *head);
    for (int m = 0; m <= oldMods; m++) head[m] = SIZE_MAX;
    for (size_t k = levMod.n; k-- > 0; ) { next[k] = head[levMod.v[k].at + 1]; head[levMod.v[k].at + 1] = k; }
    for (int m = -1; m < oldMods; m++) { if (m >= 0) ms[n++] = d->mods[m]; for (size_t k = head[m + 1]; k != SIZE_MAX; k = next[k]) ms[n++] = d->mods[(size_t)oldMods + k]; }
    free(d->mods); d->mods = ms; d->capmods = d->nmods; free(next); free(head);
  }
  printf("%s: %d declarations replaced, %zu new; %zu modules added\n", path, replaced, nnew, levMod.n);
  if (levWithout.n) printf("%s: %zu declarations of the export left out, they do not fit these levels\n", path, levWithout.n);
  im_free(&mods); im_free(&done); im_free(&before); im_free(&after); free(modOf);
}

/* the export before the level file is read: declarations and modules of its own; the tables are set after, as they move */
static Nd *plainNew(Nd *d) {
  Nd *q = xmalloc(sizeof *q); *q = *d; q->next = NULL; q->need = NULL; im_init(&q->declOf, 1024); im_init(&q->owner, 1024);
  q->decls = xmalloc((size_t)(d->ndecls ? d->ndecls : 1) * sizeof(NdDecl)); memcpy(q->decls, d->decls, (size_t)d->ndecls * sizeof(NdDecl)); q->capdecls = d->ndecls;
  for (int k = 0; k < q->ndecls; k++) { int c = nd_constName(q, q->decls[k].name); if (!im_find(&q->declOf, (uint64_t)c, NULL)) im_insert(&q->declOf, (uint64_t)c, (uint64_t)k); }
  q->mods = xmalloc((size_t)(d->nmods ? d->nmods : 1) * sizeof(NdModule)); q->capmods = d->nmods;
  for (int m = 0; m < d->nmods; m++) { NdModule *x = &q->mods[m]; *x = d->mods[m]; x->cap = x->n; x->decls = xmalloc((size_t)(x->n ? x->n : 1) * sizeof(int)); memcpy(x->decls, d->mods[m].decls, (size_t)x->n * sizeof(int)); }
  return q;
}
Nd *nd_plain(Nd *d) { return d->plain ? d->plain : d; }
Nd *nd_input(Nd *d) { return d->input ? d->input : nd_plain(d); }
/* to: also in the tables of from, which have grown and moved */
static void tables(Nd *to, const Nd *from) { to->text = from->text; to->names = from->names; to->levels = from->levels; to->exprs = from->exprs; to->us = from->us; }

static Nd *opened = NULL;
static void idsInit(NdIds *t) { im_init(&t->other, 64); t->direct = 0; }
static bool noLevels = false;
Nd *nd_openAlone(const char *path) { noLevels = true; Nd *d = nd_open(path); noLevels = false; return d; }
Nd *nd_open(const char *path) {
  size_t n = exportLen(path);
  for (Nd *d = opened; d; d = d->next) if (strlen(d->path) == n && memcmp(d->path, path, n) == 0) return d;
  Nd *d = xcalloc(1, sizeof *d); d->path = xmalloc(n + 1); memcpy(d->path, path, n); d->path[n] = 0;
  im_init(&d->declOf, 1024); im_init(&d->owner, 1024); idsInit(&d->nameIds); idsInit(&d->levelIds); idsInit(&d->exprIds);
  /* the empty name and the level zero have the number 0 and no line */
  GROW(d->names, d->nnames, d->capnames, 4096); memset(&d->names[0], 0, sizeof(NdName)); d->names[0].id = -1; d->nnames = 1; idNew(&d->nameIds, 0, 0);
  GROW(d->levels, d->nlevels, d->caplevels, 4096); memset(&d->levels[0], 0, sizeof(NdLevel)); d->levels[0].k = L_ZERO; d->nlevels = 1; idNew(&d->levelIds, 0, 0);
  fileName = d->path; lineNo = 0; metaSeen = false;
  double t0 = now_sec();
  const char *levels = getenv("EXPOUND_LEVELS"), *input = getenv("EXPOUND_LEVELS_INPUT"); if (noLevels) levels = input = NULL; sha.on = levels || input || wantSha || getenv("EXPOUND_HASHES"); if (sha.on) shaStart();
  eachLine(d->path, exportLine, d);
  if (sha.on) { shaEnd(); memcpy(d->sha, nd_sha, sizeof d->sha); }
  sha.on = false;
  if (!metaSeen) bad("an empty file");
  readModules(d);
  d->first[0] = d->nnames; d->first[1] = d->nlevels; d->first[2] = d->nexprs;
  if (levels || input) {
    nd_projFns(d); Nd *q = plainNew(d), *r = NULL; if (levels) readLevels(d, levels);
    tables(q, d);
    if (input) {   /* its numbers go on from the export's too, its entries come after the other file's */
      r = plainNew(q); tables(r, d);
      r->ntext = d->ntext; r->captext = d->captext; r->nnames = d->nnames; r->capnames = d->capnames; r->nlevels = d->nlevels; r->caplevels = d->caplevels; r->nexprs = d->nexprs; r->capexprs = d->capexprs; r->nus = d->nus; r->capus = d->capus;
      im_init(&r->nameIds.other, 64); im_init(&r->levelIds.other, 64); im_init(&r->exprIds.other, 64);
      levelsInput = true; readLevels(r, input); levelsInput = false; tables(d, r); tables(q, r);
    }
    d->plain = q; d->input = r;
  }
  const char *split = getenv("EXPOUND_SPLIT"); if (split && *split) splitModule(d, split);
  printf("%s: %d declarations in %d modules, %zu names, %zu levels, %zu expressions; read in %.2f s, %.0f MB\n", d->path, d->ndecls, d->nmods, d->nnames - 1, d->nlevels - 1, d->nexprs,
         now_sec() - t0, (double)(d->captext + d->capnames * sizeof(NdName) + d->caplevels * sizeof(NdLevel) + d->capexprs * sizeof(NdExpr) + d->capus * 4 + (size_t)d->capdecls * sizeof(NdDecl)) / 1048576.0);
  d->next = opened; opened = d; return d;
}
Nd *nd_first(void) { return opened; }
NdModule *nd_module(Nd *d, const char *path) {
  size_t n = exportLen(path); if (path[n] != '#') return d->nmods == 1 ? &d->mods[0] : NULL;
  for (int k = 0; k < d->nmods; k++) if (strcmp(d->mods[k].name, path + n + 1) == 0) return &d->mods[k];
  return NULL;
}

/* ---------------- the implementations put in place ---------------- */
int nd_implName(int c) { const char *s = name_str(c); return strncmp(s, "Impl.", 5) == 0 ? name_intern(s + 5) : c; }
NdDecl *nd_decl(Nd *d, const char *pre, int c) {
  Str b; str_init(&b); str_add(&b, pre); str_add(&b, name_str(c)); int i = name_intern(b.s); str_free(&b);
  uint64_t v; return im_find(&d->declOf, (uint64_t)i, &v) ? &d->decls[v] : NULL;
}
/* the inductive types, with their constructors and recursors, that the model has */
static bool native(const char *s) {
  static const char *const ns[] = {"Nat", "Nat.zero", "Nat.succ", "Nat.rec", "Eq", "Eq.refl", "Eq.rec", "PEmpty", "PEmpty.rec", "Bool", "Bool.false", "Bool.true", "Bool.rec",
                                   "List", "List.nil", "List.cons", "List.rec", "Acc", "Acc.intro", "Acc.rec", "WType", "WType.mk", "WType.rec", NULL};
  for (int k = 0; ns[k]; k++) if (strcmp(s, ns[k]) == 0) return true;
  return false;
}
static bool isStructure(const NdDecl *x) { return x && x->kind == ND_IND && x->ni == 0 && !x->flag && x->nlist == 1; }
bool nd_implemented(Nd *d, int k, NdDecl *out, int *name) {
  NdDecl *x = &d->decls[k]; int c = nd_constName(d, x->name), o = nd_implName(c); *out = *x; *name = o;
  if (x->level) return true;
  if (o != c) return !nd_decl(d, "", o);
  const char *s = name_str(c); if (native(s)) return true;
  NdDecl *i = nd_decl(d, "Impl.", c);
  if (i) { *out = *i; out->name = x->name; out->type = x->type; out->lps = x->lps; out->nlps = x->nlps; out->left |= x->left; if (x->bad) out->bad = x->bad; return true; }
  if (x->kind == ND_IND) return isStructure(x);
  if (x->kind == ND_CTOR) return isStructure(nd_decl(d, "", nd_constName(d, x->value)));
  size_t n = strlen(s);
  if (x->kind == ND_REC && n > 4 && strcmp(s + n - 4, ".rec") == 0) return isStructure(nd_decl(d, "", name_intern_n(s, n - 4)));
  return true;
}
/* S.field, defined as fun ps (x : S ps) => x.i */
void nd_projFns(Nd *d) {
  if (d->projFnMade) return;
  d->projFnMade = true; im_init(&d->projFn, 1024); im_init(&d->isProjFn, 1024);
  for (int k = 0; k < d->ndecls; k++) {
    NdDecl *x = &d->decls[k]; if (x->kind != ND_DEF && x->kind != ND_THM) continue;
    NdExpr *e = &d->exprs[x->value]; int n = 0; while (e->k == NE_LAM) { e = &d->exprs[e->b]; n++; }
    if (e->k != NE_PROJ || n == 0 || d->exprs[e->c].k != NE_BVAR || d->exprs[e->c].a != 0 || !sameName(d, d->names[x->name].pre, e->a)) continue;
    int s = nd_constName(d, e->a); NdDecl *t = nd_decl(d, "", s);
    if (t && t->kind == ND_IND && t->np == n - 1) { int c = nd_constName(d, x->name); im_insert(&d->projFn, pair_key((uint32_t)s, e->b), (uint64_t)c); im_insert(&d->isProjFn, (uint64_t)c, 1); }
  }
}
int nd_projFn(Nd *d, int s, int field) { uint64_t v; return im_find(&d->projFn, pair_key((uint32_t)s, (uint32_t)field), &v) ? (int)v : -1; }
bool nd_projFnOf(Nd *d, int c) { return im_find(&d->isProjFn, (uint64_t)c, NULL); }

/* ---------------- expressions by content ---------------- */
typedef struct { uint32_t a, b, c, k; } Key;   /* an expression: its parts by the first number of their content; a CONST's levels as a list's number */
static struct { Key *v; size_t n, cap; uint32_t *tab; size_t mask; IMap lists, lv[4]; uint32_t nlists, nlv; } shr;
size_t nd_shareExprs, nd_shareLevels;
static uint32_t shareList(const uint32_t *us, uint32_t n) {   /* 0: the empty list */
  uint32_t r = 0; uint64_t v;
  while (n-- > 0) { uint64_t key = pair_key(us[n], r); if (im_find(&shr.lists, key, &v)) r = (uint32_t)v; else { im_insert(&shr.lists, key, ++shr.nlists); r = shr.nlists; } }
  return r;
}
static uint32_t shareLv(int kind, uint32_t a, uint32_t b, uint32_t number, bool *made) {
  int t = kind == L_PARAM ? 0 : kind == L_SUCC ? 1 : kind == L_MAX ? 2 : 3; uint64_t v, key = pair_key(a, t < 2 ? 0 : b);
  *made = !im_find(&shr.lv[t], key, &v); if (!*made) return (uint32_t)v;
  im_insert(&shr.lv[t], key, number); return number;
}
uint32_t nd_shareLevel(int kind, uint32_t a, uint32_t b, bool *made) { uint32_t r = shareLv(kind, a, b, shr.nlv, made); if (*made) shr.nlv++; return r; }
/* where the key is in the table, or the free place for it */
static size_t shareAt(const Key *x) {
  size_t i = mix64(mix64(pair_key(x->a, x->b) + 0x9E3779B97F4A7C15ULL) + pair_key(x->c, x->k)) & shr.mask;
  for (; shr.tab[i] != UINT32_MAX; i = (i + 1) & shr.mask) { Key *y = &shr.v[shr.tab[i]]; if (y->a == x->a && y->b == x->b && y->c == x->c && y->k == x->k) break; }
  return i;
}
static void shareRoom(size_t n) {
  if (2 * n <= shr.mask) return;
  size_t c = 1024; while (c < 2 * n + 2) c *= 2;
  uint32_t *old = shr.tab; size_t on = old ? shr.mask + 1 : 0; shr.tab = xmalloc(c * sizeof(uint32_t)); memset(shr.tab, 0xFF, c * sizeof(uint32_t)); shr.mask = c - 1;
  for (size_t k = 0; k < on; k++) if (old[k] != UINT32_MAX) shr.tab[shareAt(&shr.v[old[k]])] = old[k];
  free(old);
}
void nd_shareInit(Nd *d, bool impl) {
  bool made; memset(&shr, 0, sizeof shr); im_init(&shr.lists, 1024); for (int t = 0; t < 4; t++) im_init(&shr.lv[t], 1024);
  uint32_t *lv = xmalloc(d->nlevels * sizeof(uint32_t)), *us = NULL; size_t cap = 0; nd_shareLevels = nd_shareExprs = 0;
  for (size_t i = 0; i < d->nlevels; i++) {
    NdLevel *l = &d->levels[i]; lv[i] = 0;
    if (l->k != L_ZERO) { lv[i] = shareLv(l->k, l->k == L_PARAM ? (uint32_t)nd_name(d, l->a) : lv[l->a], l->k == L_MAX || l->k == L_IMAX ? lv[l->b] : 0, (uint32_t)i, &made); nd_shareLevels += made; }
  }
  shr.nlv = pos32(d->nlevels);
  /* first[i]: the first expression of i's content */
  uint32_t *first = xmalloc((d->nexprs ? d->nexprs : 1) * sizeof(uint32_t)); shr.cap = d->nexprs + 1024; shr.v = xmalloc(shr.cap * sizeof(Key)); shareRoom(d->nexprs + d->nexprs / 8);
  for (size_t i = 0; i < d->nexprs; i++) {
    NdExpr e = d->exprs[i]; Key x = { 0, 0, 0, e.k };
    switch (e.k) {
      case NE_BVAR: x.a = e.a; break;
      case NE_SORT: x.a = lv[e.a]; break;
      case NE_CONST: {
        if (e.c > cap) { cap = 2 * e.c; us = xrealloc(us, cap * sizeof(uint32_t)); }
        for (uint32_t k = 0; k < e.c; k++) us[k] = lv[d->us[e.b + k]];
        int c = nd_constName(d, e.a); x.a = (uint32_t)(impl ? nd_implName(c) : c); x.b = shareList(us, e.c); break;
      }
      case NE_PROJ: x.a = (uint32_t)nd_constName(d, e.a); x.b = e.b; x.c = first[e.c]; break;
      case NE_LET: x.c = first[e.c]; x.a = first[e.a]; x.b = first[e.b]; break;
      case NE_NAT: case NE_STR: x.a = (uint32_t)name_intern_n(d->text + e.a, e.b); break;
      default: x.a = first[e.a]; x.b = first[e.b];
    }
    shr.v[i] = x; size_t at = shareAt(&x);
    if (shr.tab[at] == UINT32_MAX) { shr.tab[at] = (uint32_t)i; nd_shareExprs++; }
    first[i] = shr.tab[at];
  }
  shr.n = d->nexprs; free(first); free(lv); free(us);
}
uint32_t nd_share(NdExpr e, const uint32_t *us, bool *made) {
  Key x = { e.a, e.b, e.c, e.k }; if (e.k == NE_CONST) { x.b = shareList(us, e.c); x.c = 0; }
  shareRoom(shr.n + 1); size_t at = shareAt(&x); *made = shr.tab[at] == UINT32_MAX;
  if (*made) { GROW(shr.v, shr.n, shr.cap, 1024); shr.tab[at] = pos32(shr.n); shr.v[shr.n++] = x; }
  return shr.tab[at];
}

/* ---------------- what of the export does not fit a level file ---------------- */
uint8_t *nd_misfits(Nd *d, bool impl, const IMap *other, int *n) {
  uint8_t *no = xcalloc((size_t)(d->ndecls ? d->ndecls : 1), 1), *bad_ = xmalloc(d->nexprs ? d->nexprs : 1); int *num_ = xmalloc((d->nnames ? d->nnames : 1) * sizeof(int));
  IMap gone; im_init(&gone, 256); *n = 0;
  for (bool more = true; more; ) {
    more = false; for (size_t k = 0; k < d->nnames; k++) num_[k] = -3;   /* a constant's number of levels, -1: not known, -2: it is gone, -3: not looked up */
#define COUNT(a_) ({ uint32_t a = (a_); if (num_[a] == -3) { uint64_t v; int c = nd_constName(d, a); if (impl) c = nd_implName(c); \
      NdDecl *x = nd_decl(d, "", c); if (!x && impl) x = nd_decl(d, "Impl.", c); \
      num_[a] = im_find(&gone, (uint64_t)c, NULL) ? -2 : other && im_find((IMap *)other, (uint64_t)c, &v) ? (int)v - 1 : x ? x->nlps : -1; } num_[a]; })
    for (size_t i = 0; i < d->nexprs; i++) {     /* an expression comes after its parts */
      NdExpr *e = &d->exprs[i]; uint8_t b = 0;
      switch (e->k) {
        case NE_CONST: { int c = COUNT(e->a); b = c == -2 || (c >= 0 && c != (int)e->c); break; }
        case NE_APP: case NE_LAM: case NE_PI: b = bad_[e->a] | bad_[e->b]; break;
        case NE_LET: b = bad_[e->a] | bad_[e->b] | bad_[e->c]; break;
        case NE_PROJ: b = bad_[e->c] | (COUNT(e->a) == -2); break;
        default: break;
      }
      bad_[i] = b;
    }
#undef COUNT
    for (int m = 0; m < d->nmods; m++) for (int q = 0; q < d->mods[m].n; q++) {
      int k = d->mods[m].decls[q], c; NdDecl y, *x = &y;
      if (!impl) { y = d->decls[k]; c = nd_constName(d, y.name); } else if (!nd_implemented(d, k, &y, &c)) continue;
      if (no[k] || x->level || x->bad || (other && im_find((IMap *)other, (uint64_t)c, NULL))) continue;
      bool b = bad_[x->type]; if (x->kind == ND_DEF || x->kind == ND_THM || x->kind == ND_OPAQUE) b |= bad_[x->value];
      if (x->kind == ND_REC) for (int r = 0; r < x->nlist; r++) b |= bad_[x->list[3 * r + 2]];
      if (b) { no[k] = 1; ++*n; more = true; im_update(&gone, (uint64_t)c, 1); }
    }
  }
  im_free(&gone); free(bad_); free(num_); return no;
}
void nd_fits(Nd *d, bool impl, bool (*wanted)(const char *name)) {
  if (!d->plain) return;
  int n, some = 0; uint8_t *no = nd_misfits(d, impl, NULL, &n); char m[1200]; size_t at = 0; m[0] = 0;
  for (int k = 0; n && k < d->ndecls; k++) if (no[k]) {
    NdDecl y; int c = nd_constName(d, d->decls[k].name); if (!impl) y = d->decls[k]; else nd_implemented(d, k, &y, &c);
    if (y.left || !wanted(name_str(c)) || !nd_need(d, k)) continue;
    if (some++ < 3) { int w = snprintf(m + at, sizeof m - at, " %.300s", name_str(c)); at += w > 0 ? (size_t)w : 0; }
  }
  free(no); if (!some) return;
  char b[2000]; snprintf(b, sizeof b, "the level file does not go with the export: %d declarations of the export use constants that have another number of levels in the file, and it does not name them as left out (\"without\"):%s%s. Write it again from its modules", some, m, some > 3 ? " .." : "");
  raise_fail(b);
}

/* ---------------- what given theorems need (EXPOUND_THEOREMS) ---------------- */
extern void tc_natOpNeeds(int c, void (*f)(int));
extern bool stagesOn(void);
/* the declarations as they are checked, in the modules' order; unit: the first of an inductive type's with its constructors
   and recursors (types declared together are one), for others itself */
typedef struct { NdDecl d; int k, name, unit; bool need; } NeedDecl;
static struct { NeedDecl *v; int n, cap; IMap of, iota; int *todo; int ntodo, captodo; uint8_t *seen; uint32_t *st; size_t nst, capst; uint8_t *decls; Nd *d; bool impl; } nee;
const char *nd_theorems(void) { const char *s = getenv("EXPOUND_THEOREMS"); return s && *s ? s : NULL; }
static int needConst(uint32_t name) { int c = nd_constName(nee.d, name); return nee.impl ? nd_implName(c) : c; }
static void needAt(int i) {
  if (nee.v[i].need) return;
  nee.v[i].need = true; GROW(nee.todo, nee.ntodo, nee.captodo, 1024); nee.todo[nee.ntodo++] = i;
}
static void needName(int c) { uint64_t i; if (im_find(&nee.of, (uint64_t)c, &i)) needAt((int)i); }
static void needStr(const char *s) { needName(name_intern(s)); }
static void needExpr(uint32_t root) {
#define PUSH(j) do { uint32_t j_ = (j); if (!nee.seen[j_]) { nee.seen[j_] = 1; GROW(nee.st, nee.nst, nee.capst, 4096); nee.st[nee.nst++] = j_; } } while (0)
  PUSH(root);
  while (nee.nst) {
    NdExpr e = nee.d->exprs[nee.st[--nee.nst]];
    switch (e.k) {
      case NE_CONST: needName(needConst(e.a)); break;
      case NE_APP: case NE_LAM: case NE_PI: PUSH(e.a); PUSH(e.b); break;
      case NE_LET: PUSH(e.a); PUSH(e.b); PUSH(e.c); break;
      case NE_PROJ: {
        /* the structure, and what takes the place of a proof's projection (implProj in loader.c) */
        int s = nd_constName(nee.d, e.a); needName(s); PUSH(e.c);
        if (nee.impl) { int f = nd_decl(nee.d, "Impl.", s) ? nd_projFn(nee.d, s, (int)e.b) : -1; if (f >= 0) needName(f);
          else if (nd_decl(nee.d, "Impl.", s)) { Str b; str_init(&b); str_addf(&b, "%s.rec", name_str(s)); needStr(b.s); str_free(&b); } }   /* without one: the recursor, an own declaration here */
        break;
      }
      case NE_NAT: needStr("Nat"); break;   /* with zero and succ */
      case NE_STR: needStr("Nat"); needStr("String.ofList"); needStr("List"); needStr("Char"); needStr("Char.ofNat"); break;
      default: break;
    }
  }
#undef PUSH
}
/* what the checker uses at a constant without its name being in a term */
static void needImplicit(NeedDecl *x) {
  uint64_t v; const char *s = name_str(x->name);
  tc_natOpNeeds(x->name, needName);                               /* operations on literals */
  for (int i = im_find(&nee.iota, (uint64_t)x->name, &v) ? (int)v : -1; i >= 0; ) {   /* an implemented recursor's equations */
    needAt(i); i = im_find(&nee.iota, (uint64_t)1 << 32 | (uint32_t)i, &v) ? (int)v : -1;
  }
  if (x->d.kind == ND_QUOT) { needStr("Quot"); needStr("Quot.mk"); needStr("Quot.lift"); needStr("Quot.ind"); needStr("Eq"); }
  if (!stagesOn()) return;
  Str b; str_init(&b); str_addf(&b, "%s._stage", s); needStr(b.s); str_free(&b);
  if (strcmp(s, "Cardinal") == 0) needStr("Cardinal.mk");         /* cardAt in tc.c */
}
/* the recursor that an equation ImplAux.Iota.* is a rule of (tc_addEqRule), -1: none */
static int iotaOf(uint32_t type) {
  NdExpr *x = nee.d->exprs, e = x[type]; while (e.k == NE_PI) e = x[e.b];
  if (e.k != NE_APP) return -1;
  e = x[e.a]; if (e.k != NE_APP) return -1;
  e = x[e.b]; while (e.k == NE_APP) e = x[e.a];
  return e.k == NE_CONST ? needConst(e.a) : -1;
}
static int notThere;   /* names after "optional" that the export does not have */
static void needRoot(const char *s, size_t n) {
  while (n && (*s == ' ' || *s == '\t')) { s++; n--; }
  while (n && (s[n - 1] == ' ' || s[n - 1] == '\t' || s[n - 1] == '\r')) n--;
  if (n == 0) return;
  char m[700];
  if (n > 7 && memcmp(s, "module ", 7) == 0) {
    int i = 0; bool any = false;
    for (int q = 0; q < nee.d->nmods; q++) {
      NdModule *o = &nee.d->mods[q]; bool it = strlen(o->name) == n - 7 && memcmp(o->name, s + 7, n - 7) == 0; any |= it;
      for (int k = 0; k < o->n; k++) if (i < nee.n && nee.v[i].k == o->decls[k]) { if (it && nee.v[i].d.kind == ND_THM) needAt(i); i++; }
    }
    if (!any) { snprintf(m, sizeof m, "EXPOUND_THEOREMS: the export has no module %.*s", (int)(n - 7 < 500 ? n - 7 : 500), s + 7); raise_fail(m); }
    return;
  }
  bool opt = n > 9 && memcmp(s, "optional ", 9) == 0; if (opt) { s += 9; n -= 9; }
  uint64_t i; bool there = im_find(&nee.of, (uint64_t)name_intern_n(s, n), &i);
  if (opt && (!there || nee.v[i].d.left)) { notThere++; return; }
  if (!there) { snprintf(m, sizeof m, "EXPOUND_THEOREMS: the export has no declaration %.*s", (int)(n < 500 ? n : 500), s); raise_fail(m); }
  needAt((int)i);
}
static void needAll(Nd *d) {
  const char *r = nd_theorems(); memset(&nee, 0, sizeof nee); nee.d = d; nee.impl = getenv("EXPOUND_IMPLEMENTATIONS") != NULL; if (nee.impl) nd_projFns(d);
  im_init(&nee.of, 1024); im_init(&nee.iota, 256); int unit = 0, last = -1;
  for (int m = 0; m < d->nmods; m++) { last = -1; for (int q = 0; q < d->mods[m].n; q++) {
    GROW(nee.v, nee.n, nee.cap, 1024); NeedDecl *x = &nee.v[nee.n]; memset(x, 0, sizeof *x); x->k = d->mods[m].decls[q];
    if (!nee.impl) { x->d = d->decls[x->k]; x->name = nd_constName(d, x->d.name); } else if (!nd_implemented(d, x->k, &x->d, &x->name)) continue;
    int kind = x->d.kind, i = nee.n++;
    if (kind < ND_IND || last < ND_IND || (kind == ND_IND && last != ND_IND)) unit = i;
    x->unit = unit; last = kind; if (!im_find(&nee.of, (uint64_t)x->name, NULL)) im_insert(&nee.of, (uint64_t)x->name, (uint64_t)i);
    if (strncmp(name_str(x->name), "ImplAux.Iota.", 13) == 0) {   /* a list for each recursor: its first, then by the place of the one before */
      int c = iotaOf(x->d.type); uint64_t f; if (c < 0) continue;
      if (im_find(&nee.iota, (uint64_t)c, &f)) im_update(&nee.iota, (uint64_t)1 << 32 | (uint32_t)i, f);
      im_update(&nee.iota, (uint64_t)c, (uint64_t)i);
    }
  } }
  /* a type whose constructors a level file has left out (nothing used them) is on its own: not of one block with the next type */
  for (int i = 0; i < nee.n; i++) {
    NeedDecl *x = &nee.v[i]; bool all = true; if (x->d.kind != ND_IND) continue;
    for (int q = 0; q < x->d.nlist; q++) all &= im_find(&nee.of, (uint64_t)needConst(x->d.list[q]), NULL);
    if (all) continue;
    int u = x->unit; if (u != i) raise_fail("EXPOUND_THEOREMS: a type without its constructors within a block of types");
    for (int q = i + 1; q < nee.n && nee.v[q].unit == u; q++) nee.v[q].unit = i + 1;
  }
  nee.seen = xcalloc(d->nexprs ? d->nexprs : 1, 1); nee.decls = xcalloc((size_t)(d->ndecls ? d->ndecls : 1), 1);
  if (*r == '@') {
    FILE *in = fopen(r + 1, "rb"); char *b = xmalloc(1 << 16); if (!in) { snprintf(b, 700, "EXPOUND_THEOREMS: cannot read %.500s", r + 1); raise_fail(b); }
    while (fgets(b, 1 << 16, in)) { size_t n = strlen(b); if (n && b[n - 1] == '\n') n--; needRoot(b, n); }
    fclose(in); free(b);
  } else for (const char *s = r; ; ) { const char *e = strchr(s, ','); needRoot(s, e ? (size_t)(e - s) : strlen(s)); if (!e) break; s = e + 1; }
  if (!nee.ntodo) raise_fail("EXPOUND_THEOREMS names nothing");
  int roots = nee.ntodo;
  if (stagesOn()) { needStr("Eq"); needStr("funext"); }           /* the equations that the checker makes itself (stageRec in tc.c, stages.c) */
  for (int at = 0; at < nee.ntodo; at++) {
    int i = nee.todo[at]; NeedDecl *x = &nee.v[i]; NdDecl *y = &x->d; nee.decls[x->k] = 1;
    needExpr(y->type); if (y->kind == ND_DEF || y->kind == ND_THM || y->kind == ND_OPAQUE) needExpr(y->value);
    if (y->kind == ND_REC) for (int q = 0; q < y->nlist; q++) needExpr(y->list[3 * q + 2]);
    if (y->kind == ND_CTOR) needName(nd_constName(d, y->value));
    if (y->kind >= ND_IND) for (int q = x->unit; q < nee.n && nee.v[q].unit == x->unit; q++) needAt(q);
    needImplicit(x);
  }
  printf("%s: %d declarations named by EXPOUND_THEOREMS need %d of %d\n", d->path, roots, nee.ntodo, nee.n);
  if (notThere) printf("%s: %d of the optional names are not there\n", d->path, notThere);
  d->need = nee.decls; free(nee.v); free(nee.todo); free(nee.seen); free(nee.st); im_free(&nee.of); im_free(&nee.iota);
}
bool nd_need(Nd *d, int k) { if (!nd_theorems()) return true; if (!d->need) needAll(d); return d->need[k]; }

/* ---------------- what each module says and uses (nd_moduleKeys) ---------------- */
typedef struct { uint64_t a, b; } Two;   /* 128 bits */
static uint64_t mixUp(uint64_t x) { x ^= x >> 33; x *= 0xff51afd7ed558ccdULL; x ^= x >> 33; x *= 0xc4ceb9fe1a85ec53ULL; return x ^ x >> 33; }
static Two twoI(Two h, uint64_t i) { return (Two){ mixUp(h.a * 0x9E3779B97F4A7C15ULL + i + 1), mixUp((h.b ^ mixUp(i + 0x51ED270B)) * 0xD6E8FEB86659FD93ULL + 7) }; }
static Two twoH(Two h, Two x) { return twoI(twoI(h, x.a), x.b); }
static Two twoS(Two h, const char *s, size_t n) { h = twoI(h, n); for (size_t k = 0; k < n; k++) h = twoI(h, (unsigned char)s[k]); return h; }
static struct { Two *lv, *ex; IMap names; Two *nm; int nnm, capnm; IMap of; uint32_t *seen, *mark; int now; uint32_t *st; size_t nst, capst; int *deps, ndeps, capdeps; Nd *d; } mk;
static Two mkName(int c) {
  uint64_t v; if (im_find(&mk.names, (uint64_t)c, &v)) return mk.nm[v];
  const char *s = name_str(c); GROW(mk.nm, mk.nnm, mk.capnm, 4096); mk.nm[mk.nnm] = twoS((Two){ 3, 5 }, s, strlen(s)); im_insert(&mk.names, (uint64_t)c, (uint64_t)mk.nnm); return mk.nm[mk.nnm++];
}
static Two mkDecl(const NdDecl *x, int name, uint64_t how) {
  Nd *d = mk.d; Two h = twoI(twoI((Two){ 11, 13 }, how), x->kind); h = twoH(h, mkName(name)); h = twoI(h, x->bad != NULL); h = twoI(h, x->level); if (x->left) h = twoI(h, 29); h = twoI(h, (uint64_t)x->nlps);
  for (int k = 0; k < x->nlps; k++) h = twoH(h, mkName(nd_name(d, x->lps[k])));
  h = twoH(h, mk.ex[x->type]);
  if (x->kind == ND_DEF || x->kind == ND_THM || x->kind == ND_OPAQUE) h = twoH(h, mk.ex[x->value]);
  if (x->kind == ND_CTOR) h = twoH(h, mkName(nd_constName(d, x->value)));
  h = twoI(twoI(twoI(twoI(twoI(twoI(twoI(h, (uint64_t)(int64_t)x->hint), (uint64_t)x->np), (uint64_t)x->ni), (uint64_t)x->nmot), (uint64_t)x->nmin), (uint64_t)x->nf), x->flag);
  if (x->kind == ND_IND) for (int k = 0; k < x->nlist; k++) h = twoH(h, mkName(nd_constName(d, x->list[k])));
  if (x->kind == ND_REC) for (int k = 0; k < x->nlist; k++) h = twoH(twoI(twoH(h, mkName(nd_constName(d, x->list[3 * k]))), x->list[3 * k + 1]), mk.ex[x->list[3 * k + 2]]);
  return h;
}
static void mkUse(int c) { uint64_t m; if (im_find(&mk.of, (uint64_t)c, &m) && mk.mark[m] != (uint32_t)mk.now) { mk.mark[m] = (uint32_t)mk.now; GROW(mk.deps, mk.ndeps, mk.capdeps, 64); mk.deps[mk.ndeps++] = (int)m; } }
static void mkUses(uint32_t root) {
  Nd *d = mk.d;
#define PUSH(j) do { uint32_t j_ = (j); if (mk.seen[j_] != (uint32_t)mk.now) { mk.seen[j_] = (uint32_t)mk.now; GROW(mk.st, mk.nst, mk.capst, 4096); mk.st[mk.nst++] = j_; } } while (0)
  PUSH(root);
  while (mk.nst) {
    NdExpr e = d->exprs[mk.st[--mk.nst]];
    switch (e.k) {
      case NE_CONST: mkUse(nd_implName(nd_constName(d, e.a))); break;
      case NE_APP: case NE_LAM: case NE_PI: PUSH(e.a); PUSH(e.b); break;
      case NE_LET: PUSH(e.a); PUSH(e.b); PUSH(e.c); break;
      case NE_PROJ: { int s = nd_constName(d, e.a), f = nd_projFn(d, s, (int)e.b); mkUse(s); if (f >= 0) mkUse(f); PUSH(e.c); break; }
      case NE_NAT: mkUse(name_intern("Nat")); break;
      case NE_STR: mkUse(name_intern("String.ofList")); mkUse(name_intern("List")); mkUse(name_intern("Char")); mkUse(name_intern("Char.ofNat")); break;
      default: break;
    }
  }
#undef PUSH
}
static bool mkAll(const char *s) {   /* what the programs use at terms that do not name it */
  static const char *const w[] = { "Nat", "Bool", "Quot", "Eq", "ImplAux.NatOp", "ImplAux.DPair", "ImplAux.NPair", "ImplAux.BPair", "funext" };
  for (size_t k = 0; k < sizeof w / sizeof *w; k++) { size_t n = strlen(w[k]); if (strncmp(s, w[k], n) == 0 && (s[n] == 0 || (s[n] == '.' && (k >= 4 || !strchr(s + n + 1, '.'))))) return true; }
  return false;
}
void nd_moduleKeys(const char *path, FILE *out, bool (*wanted)(const char *kind, const char *name)) {
  static const char *const kn[] = { "axiom", "def", "thm", "opaque", "quot", "ind", "ctor", "rec" };
  nd_shaOn(); Nd *d = nd_open(path); memset(&mk, 0, sizeof mk); mk.d = d; nd_projFns(d); im_init(&mk.names, 4096); im_init(&mk.of, 4096);
  mk.lv = xmalloc((d->nlevels + 1) * sizeof(Two)); mk.ex = xmalloc((d->nexprs + 1) * sizeof(Two)); mk.seen = xcalloc(d->nexprs + 1, sizeof(uint32_t)); mk.mark = xcalloc((size_t)d->nmods + 1, sizeof(uint32_t));
  for (size_t i = 0; i < d->nlevels; i++) {   /* each after its parts */
    NdLevel l = d->levels[i]; Two h = twoI((Two){ 17, 19 }, l.k);
    if (l.k == L_PARAM) h = twoH(h, mkName(nd_name(d, l.a))); else if (l.k != L_ZERO) { h = twoH(h, mk.lv[l.a]); if (l.k != L_SUCC) h = twoH(h, mk.lv[l.b]); }
    mk.lv[i] = h;
  }
  for (size_t i = 0; i < d->nexprs; i++) {
    NdExpr e = d->exprs[i]; Two h = twoI((Two){ 23, 29 }, e.k);
    switch (e.k) {
      case NE_BVAR: h = twoI(h, e.a); break;
      case NE_SORT: h = twoH(h, mk.lv[e.a]); break;
      case NE_CONST: h = twoI(twoH(h, mkName(nd_constName(d, e.a))), e.c); for (uint32_t k = 0; k < e.c; k++) h = twoH(h, mk.lv[d->us[e.b + k]]); break;
      case NE_APP: case NE_LAM: case NE_PI: h = twoH(twoH(h, mk.ex[e.a]), mk.ex[e.b]); break;
      case NE_LET: h = twoH(twoH(twoH(h, mk.ex[e.a]), mk.ex[e.b]), mk.ex[e.c]); break;
      case NE_PROJ: h = twoH(twoI(twoH(h, mkName(nd_constName(d, e.a))), e.b), mk.ex[e.c]); break;
      default: h = twoS(h, d->text + e.a, e.b);
    }
    mk.ex[i] = h;
  }
  NdDecl x; int c;
  for (int m = 0; m < d->nmods; m++) for (int q = 0; q < d->mods[m].n; q++) if (nd_implemented(d, d->mods[m].decls[q], &x, &c) && !im_find(&mk.of, (uint64_t)c, NULL)) im_insert(&mk.of, (uint64_t)c, (uint64_t)m);
  for (int m = 0; m < d->nmods; m++) {
    NdModule *o = &d->mods[m]; Two h = { 31, 37 }; mk.now = m + 1; mk.ndeps = 0; bool all = false;
    for (int q = 0; q < o->n; q++) {
      NdDecl *raw = &d->decls[o->decls[q]];
      if (raw->kind >= ND_QUOT) h = twoH(h, mkDecl(raw, nd_constName(d, raw->name), 1));   /* a structure's fields, also if it is implemented */
      if (!nd_implemented(d, o->decls[q], &x, &c)) continue;
      const char *s = name_str(c); bool w = !wanted || wanted(kn[x.kind], s);
      if (!w) { h = twoI(twoH(h, mkName(c)), 2); continue; }
      h = twoH(h, mkDecl(&x, c, 3)); mkUses(x.type); if (mkAll(s)) all = true;
      if (x.kind == ND_DEF || x.kind == ND_THM || x.kind == ND_OPAQUE) mkUses(x.value);
      if (x.kind == ND_CTOR) mkUse(nd_constName(d, x.value));
      if (x.kind == ND_REC) for (int k = 0; k < x.nlist; k++) mkUses(x.list[3 * k + 2]);
      if (strncmp(s, "ImplAux.Iota.", 13) == 0) {   /* an equation: used wherever its recursor is */
        NdExpr e = d->exprs[x.type]; while (e.k == NE_PI) e = d->exprs[e.b];
        uint64_t r; bool ok = e.k == NE_APP; if (ok) { e = d->exprs[e.a]; ok = e.k == NE_APP; } if (ok) { e = d->exprs[e.b]; while (e.k == NE_APP) e = d->exprs[e.a]; ok = e.k == NE_CONST && im_find(&mk.of, (uint64_t)nd_implName(nd_constName(d, e.a)), &r); }
        if (ok) fprintf(out, "rule\t%s\t%s\n", o->name, d->mods[r].name); else all = true;
      }
    }
    fprintf(out, "module\t%s\t%016llx%016llx", o->name, (unsigned long long)h.a, (unsigned long long)h.b);
    for (int k = 0; k < mk.ndeps; k++) if (mk.deps[k] != m) fprintf(out, "\t%s", d->mods[mk.deps[k]].name);
    fputc('\n', out); if (all) fprintf(out, "all\t%s\n", o->name);
  }
  fprintf(out, "export\t%s\n", d->sha);
  free(mk.lv); free(mk.ex); free(mk.seen); free(mk.mark); free(mk.st); free(mk.deps); free(mk.nm); im_free(&mk.names); im_free(&mk.of);
}
