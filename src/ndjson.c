/* The reader of Lean's own export: one JSON object a line, that numbers a name, a level or an expression, or is a
   declaration. Everything is kept in tables of numbers; no term is made here. */
#include <stdarg.h>
#include "ndjson.h"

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
/* fn on every line, the line in a buffer of its own */
static void eachLine(const char *path, void (*fn)(void *, const char *, size_t), void *arg) {
  FILE *in = fopen(path, "rb"); if (!in) { char m[600]; snprintf(m, sizeof m, "cannot read %.500s", path); raise_fail(m); }
  size_t cap = (size_t)1 << 22, n = 0; char *b = xmalloc(cap); bool end = false;
  Handler h;
  if (TRY(h)) {
    while (!end) {
      size_t r = fread(b + n, 1, cap - n, in); n += r; end = r == 0;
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

static Nd *opened = NULL;
static void idsInit(NdIds *t) { im_init(&t->other, 64); t->direct = 0; }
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
  eachLine(d->path, exportLine, d);
  if (!metaSeen) bad("an empty file");
  readModules(d);
  printf("%s: %d declarations in %d modules, %zu names, %zu levels, %zu expressions; read in %.2f s, %.0f MB\n", d->path, d->ndecls, d->nmods, d->nnames - 1, d->nlevels - 1, d->nexprs,
         now_sec() - t0, (double)(d->captext + d->capnames * sizeof(NdName) + d->caplevels * sizeof(NdLevel) + d->capexprs * sizeof(NdExpr) + d->capus * 4 + (size_t)d->capdecls * sizeof(NdDecl)) / 1048576.0);
  d->next = opened; opened = d; return d;
}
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
  if (o != c) return !nd_decl(d, "", o);
  const char *s = name_str(c); if (native(s)) return true;
  NdDecl *i = nd_decl(d, "Impl.", c);
  if (i) { *out = *i; out->name = x->name; out->type = x->type; out->lps = x->lps; out->nlps = x->nlps; if (x->bad) out->bad = x->bad; return true; }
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
