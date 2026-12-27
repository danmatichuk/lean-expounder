/* scan: what the kernel replay (Semantic/sem_cert.ML) will meet in expounder's ordered binary
   derivations (MLCB3, format.c), read without Isabelle.

     scan OUTPREFIX LIST        LIST: one derivation path a line
     scan OUTPREFIX LIST NAMES  only where the constants of NAMES (one a line) are used, OUTPREFIX.use.tsv:
       'term' lines: by which declaration, in its type or value (proofs entered too), in how many nodes;
       'derivation' lines: a derivation's nodes naming the constant, and its facts typing it (rule const)

   OUTPREFIX.mod.tsv   per module: terms, facts, counts of what the replay has no own rule for; last the rule for the universe
                       levels that the derivation names (docs/format.md), - if it names none
   OUTPREFIX.decl.tsv  per declaration: the size of its type and value as HOL terms (trees, as
                       Sem_Cert.tsize counts them, proofs 0) and as graphs
   OUTPREFIX.rule.tsv  per module and rule: how many facts
   OUTPREFIX.gap.tsv   the facts behind the counts (at most 40 of a kind in a module)
   OUTPREFIX.wrong.tsv what makes a derivation useless though each step has its reason: a declaration that rests on itself or on a
                       later one of its module (a circle), a structure without its constructor, a variable that the kernel cannot tell from
                       another one of the same number (names below) (Semantic/sem_derivs.py)
   OUTPREFIX.const.tsv with CONSTS=1: per module, the constants its derivation names, and the theorems on which its rule nat
                       rests, which it does not name (Semantic/sem_derivs.py); with a third column how one is used: nat, the
                       operation of a step on numerals, literal, grows, a type that is part of itself at a larger level */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <stdbool.h>
#include "natops.h"

typedef uint32_t u32; typedef uint64_t u64;
static unsigned char *B; static size_t N;
static void *xr(void *p, size_t n) { p = realloc(p, n ? n : 1); if (!p) { fprintf(stderr, "out of memory (%zu)\n", n); exit(1); } return p; }

/* terms: 1.. */
static unsigned char *tk, *tproof; static u32 *ta, *tb; static int64_t *vid; static double *tsz; static size_t nt, capt;
static u64 *lx;       /* what a term has besides terms, as a hash: its level, the constant and its levels, the number, the field */
static u32 *own;      /* the first typing by a rule other than infer, inferu, conv, tyconv */
static u32 *okat;     /* infer_struct known to go through for the term, from this fact on */
/* facts: 1.. */
static unsigned char *fk; static unsigned short *fr; static u32 *fl, *frh; static u64 *fp; static size_t nf, capf;
static int64_t *pool; static size_t npool, cappool;   /* np, then the premises (negative: refl), then how many aux terms, and these */
/* constants' names by term */
static char **cname; static size_t ncname, capc;
static char *rules[1024]; static int nrules;

static u64 rv(size_t *p) { u64 x = 0; int s = 0; for (;;) { unsigned char b = B[(*p)++]; x |= (u64)(b & 127) << s; if (b < 128) return x; s += 7; } }
static int64_t rz(size_t *p) { u64 x = rv(p); return (x & 1) ? -(int64_t)(x >> 1) : (int64_t)(x >> 1); }

static u64 mix(u64 a, u64 b) { a = (a ^ b) * 0x9E3779B97F4A7C15ull; a ^= a >> 29; a *= 0xBF58476D1CE4E5B9ull; return a ^ a >> 32; }
static u64 hashs(const char *s, u64 n) { u64 h = n + 7; while (n--) h = mix(h, (unsigned char)*s++); return h; }

static void need_t(void) {
  if (nt + 2 < capt) return;
  capt = capt ? capt * 2 : 1 << 20;
  tk = xr(tk, capt); tproof = xr(tproof, capt); vid = xr(vid, 8 * capt); ta = xr(ta, 4 * capt); tb = xr(tb, 4 * capt); tsz = xr(tsz, 8 * capt); lx = xr(lx, 8 * capt);
  own = xr(own, 4 * capt); okat = xr(okat, 4 * capt);
}
static void need_f(void) {
  if (nf + 2 < capf) return;
  capf = capf ? capf * 2 : 1 << 20;
  fk = xr(fk, capf); fr = xr(fr, 2 * capf); fl = xr(fl, 4 * capf); frh = xr(frh, 4 * capf); fp = xr(fp, 8 * capf);
}

enum { SORT, CONST, VAR, VARV, APP, LAM, PI, LET, LIT, PROJ };
static const char *constname(u32 t) { return tk[t] == CONST ? cname[ta[t]] : ""; }
static u32 head(u32 t) { while (tk[t] == APP) t = ta[t]; return t; }

/* PROJ: ta the structure, tb the field. VARV: ta type, tb value; binders: ta variable, tb body */
static void sizes(void) {
  for (size_t t = 1; t <= nt; t++) {
    double n = 1;
    if (!tproof[t]) switch (tk[t]) {
      case APP: n = 3 + tsz[ta[t]] + tsz[tb[t]]; break;
      case LAM: case PI: n = 4 + tsz[ta[ta[t]]] + tsz[tb[t]]; break;
      case LET: n = 4 + (tk[ta[t]] == VARV ? tsz[tb[ta[t]]] : 1) + tsz[tb[t]]; break;
      case PROJ: n = 4 + tsz[ta[t]]; break;
    }
    tsz[t] = n;
  }
}

/* the nodes the translation shows */
static u32 *mark, markn; static size_t capm; static u32 *stk; static size_t cstk;
static void push(size_t *sp, u32 t) { if (*sp + 1 >= cstk) { cstk = cstk ? cstk * 2 : 65536; stk = xr(stk, 4 * cstk); } stk[(*sp)++] = t; }
static u64 graph(u32 r) {
  if (capm < capt) { mark = xr(mark, 4 * capt); memset(mark, 0, 4 * capt); capm = capt; markn = 0; }
  markn++; u64 n = 0; size_t sp = 0; push(&sp, r);
  while (sp) {
    u32 t = stk[--sp];
    if (mark[t] == markn) continue;
    mark[t] = markn; n++;
    if (tproof[t]) continue;
    switch (tk[t]) {
      case APP: push(&sp, ta[t]); push(&sp, tb[t]); break;
      case LAM: case PI: push(&sp, ta[ta[t]]); push(&sp, tb[t]); break;
      case LET: if (tk[ta[t]] == VARV) push(&sp, tb[ta[t]]); push(&sp, tb[t]); break;
      case PROJ: push(&sp, ta[t]); break;
    }
  }
  return n;
}

/* a declaration's term with local definitions (sem_cert_lift, Sem_Cert.lifted): how many, and the size
   of what is left with all their right sides, each once; a reference counts its variables (hv) */
#define LIFT 1000
typedef struct { int64_t *v; int n; double sz; } Li;
static Li *li; static u32 *lm, lmn; static size_t capl; static u64 ldefs; static double lsum;
static int isvar(u32 t) { return tk[t] == VAR || tk[t] == VARV; }
static int islifted(u32 t) { return !tproof[t] && tk[t] >= APP && tk[t] != LIT && tsz[t] >= LIFT; }
static void addv(Li *r, int64_t x) { for (int k = 0; k < r->n; k++) if (r->v[k] == x) return; r->v = xr(r->v, 8 * (r->n + 1)); r->v[r->n++] = x; }
static double lref(u32 t);
static void lvars(Li *r, u32 t, int64_t *without) { Li q = li[t]; for (int k = 0; k < q.n; k++) if (!without || q.v[k] != *without) addv(r, q.v[k]); }
static void lgo(u32 t) {
  if (lm[t] == lmn) return;
  Li r = {0}; r.sz = 1; u32 a, b;
  if (!tproof[t]) switch (tk[t]) {
    case VAR: case VARV: addv(&r, vid[t]); break;
    case APP: a = ta[t]; b = tb[t]; r.sz = 3 + lref(a) + lref(b); lvars(&r, a, 0); lvars(&r, b, 0); break;
    case LAM: case PI: a = ta[ta[t]]; b = tb[t]; r.sz = 4 + lref(a) + lref(b); lvars(&r, a, 0); lvars(&r, b, &vid[ta[t]]); break;
    case LET: b = tb[t]; if (tk[ta[t]] != VARV) break; a = tb[ta[t]]; r.sz = 4 + lref(a) + lref(b); lvars(&r, a, 0); lvars(&r, b, &vid[ta[t]]); break;
    case PROJ: a = ta[t]; r.sz = 4 + lref(a); lvars(&r, a, 0); break;
  }
  free(li[t].v); li[t] = r; lm[t] = lmn;
  if (islifted(t)) { ldefs++; lsum += r.sz + r.n; }
}
static double lref(u32 t) { lgo(t); return islifted(t) ? 1 + 2 * li[t].n : li[t].sz; }
static void lift_start(void) {
  if (capl < capt) { li = xr(li, capt * sizeof *li); memset(li + capl, 0, (capt - capl) * sizeof *li); lm = xr(lm, 4 * capt); memset(lm + capl, 0, 4 * (capt - capl)); capl = capt; }
  lmn++; ldefs = 0; lsum = 0;
}

/* Sem_Cert.infer_struct on fact i's term, its premises given: the first node it has no rule for
   (a projection or a let without a typing of its own), 0 if none */
typedef struct { u32 t, f; } Given;
static Given *gv; static size_t ngv, capg;
static int rinfer = -1, rinferu = -1, rconv = -1, rtyconv = -1;
static long given(u32 t) { for (size_t k = ngv; k-- > 0;) if (gv[k].t == t) return gv[k].f; return -1; }
static void give(u32 f) {
  u64 o = fp[f]; int64_t n = pool[o];
  for (int64_t k = 0; k < n; k++) { int64_t q = pool[o + 1 + k]; if (q > 0 && !fk[q]) {
    if (ngv == capg) { capg = capg ? capg * 2 : 1024; gv = xr(gv, capg * sizeof(Given)); }
    gv[ngv].t = fl[q]; gv[ngv].f = (u32)q; ngv++; } }
}
static u32 gap(u32 i, u32 t0) {
  size_t sp = 0; push(&sp, t0); int first = 1;
  static u32 *done; static size_t cdone; size_t nd = 0;
  while (sp) {
    u32 t = stk[--sp];
    if (!first) {
      long q = given(t);
      if (q >= 0) { if (fr[q] != rinferu) continue; give((u32)q); goto node; }
      if (own[t] && own[t] < i) continue;
    }
    if (okat[t] && okat[t] <= i) continue;
  node:
    first = 0;
    switch (tk[t]) {
      case VARV: push(&sp, tb[t]); break;
      case APP: push(&sp, ta[t]); push(&sp, tb[t]); break;
      case LAM: push(&sp, tb[t]); break;
      case PI: push(&sp, ta[ta[t]]); push(&sp, tb[t]); break;
      case PROJ: case LET: return t;
    }
    if (nd == cdone) { cdone = cdone ? cdone * 2 : 65536; done = xr(done, 4 * cdone); }
    done[nd++] = t;
  }
  /* only what needed no premise given is known for the facts after this one */
  if (ngv == 0) for (size_t k = 0; k < nd; k++) if (!okat[done[k]]) okat[done[k]] = i;
  return 0;
}

static int in(const char *s, const char *const *l) { for (; *l; l++) if (!strcmp(s, *l)) return 1; return 0; }
static const char *const recs[] = {"Nat.rec", "Bool.rec", "List.rec", "WType.rec", "Eq.rec", "Acc.rec", 0};
static const char *const ops[] = {"Nat.add", "Nat.mul", "Nat.pred", "Nat.sub", "Nat.pow", "ImplAux.NatOp.ble", "ImplAux.NatOp.beq",
  "Nat.div", "Nat.mod", "Nat.land", "Nat.lor", "Nat.xor", "Nat.shiftLeft", "Nat.shiftRight", "Nat.gcd", "Nat.succ", 0};
static const char *const eqrules[] = {"refl", "sym", "trans", "congApp", "congFun", "congProj", "binder", "eta", "beta", "delta", "zeta",
  "pirr", "proj", "projT", "iota", "quot", "unit", "etaStruct", "eqn", "natLit", "thmEq", "natSucc", "nat", "sort", "levels", "subSort", "subPi", "sub", "stageEq", "subStage", 0};
static const char *const tyrules[] = {"var", "sort", "const", "lit", "app", "lam", "pi", "let", "proj", "conv", "tyconv", "infer", "inferu", 0};

typedef struct { char *s; size_t n; } Line;

/* ---- the order: each declaration has its place (SEQ), and all that its facts and terms rest on must come before it. For a term and for a
   fact: the one of the module's declarations with the last place that it names, itself or by what it is made of or rests on (0: none).
   A constant of another module is not looked at here: that its module is an earlier one shows in OUTPREFIX.const.tsv */
typedef struct { char *name, *kind; long seq; u32 ty, v; char *roots; size_t line; } Dcl;
static int cmpd(const void *a, const void *b) { return strcmp(((const Dcl *)a)->name, ((const Dcl *)b)->name); }
static Dcl *dc; static size_t ndc, capdc;
static u32 dclOf(const char *c) { Dcl k = {.name = (char *)c}, *r = bsearch(&k, dc, ndc, sizeof *dc, cmpd); return r ? (u32)(r - dc) + 1 : 0; }
static u32 later(u32 a, u32 b) { return !a ? b : !b ? a : dc[a - 1].seq >= dc[b - 1].seq ? a : b; }
static const char **natThms(const char *op) { for (int k = 0; natop_table[k].op; k++) if (!strcmp(natop_table[k].op, op)) return natop_table[k].thms; return NULL; }
/* a quoted name, its escapes taken off, in place; what comes after it */
static char *quoted(char *s, char **name) {
  char *w = ++s; *name = w; while (*s && *s != '"') { if (*s == '\\' && s[1]) s++; *w++ = *s++; }
  char *e = *s ? s + 1 : s; *w = 0; return e;
}
static bool declLine(char *s, Dcl *d) {   /* (d "name" kind ("u" ..) ty [value] (roots) seq) */
  s = strchr(s, '"'); if (!s) return false;
  s = quoted(s, &d->name); while (*s == ' ') s++; d->kind = s; while (*s && *s != ' ') s++; if (!*s) return false; *s++ = 0;
  if (*s++ != '(') return false;
  while (*s && *s != ')') { if (*s == '"') { char *x; s = quoted(s, &x); } else s++; }
  if (!*s) return false;
  d->ty = strtoul(s + 1, &s, 10); d->v = 0; while (*s == ' ') s++; if (*s >= '0' && *s <= '9') d->v = strtoul(s, &s, 10);
  d->roots = strchr(s, '('); s = d->roots ? strchr(d->roots, ')') : NULL; if (!s) return false;
  *s = 0; d->seq = strtol(s + 1, NULL, 10); return true;
}
static u32 *tw, *fw, *fo; static size_t captw, capfw;   /* fo: the fact that brings it, or that names a term that does */
static void order(FILE *o, const char *mod, Line *dl, size_t nd, Line *il, size_t ni) {
  ndc = 0;
  for (size_t k = 0; k < nd; k++) {
    if (ndc == capdc) { capdc = capdc ? 2 * capdc : 1024; dc = xr(dc, capdc * sizeof *dc); }
    char *s = strdup(dl[k].s); dc[ndc].line = k;
    if (declLine(s, &dc[ndc])) ndc++; else fprintf(o, "%s\t\ta declaration that is not read: %.200s\n", mod, dl[k].s);
  }
  qsort(dc, ndc, sizeof *dc, cmpd);
  if (captw < capt) { tw = xr(tw, 4 * capt); captw = capt; }
  if (capfw < capf) { fw = xr(fw, 4 * capf); fo = xr(fo, 4 * capf); capfw = capf; }
  for (size_t t = 1; t <= nt; t++) switch (tk[t]) {
    case CONST: tw[t] = dclOf(cname[ta[t]]); break;
    case VAR: case PROJ: tw[t] = tw[ta[t]]; break;
    case VARV: case APP: case LAM: case PI: case LET: tw[t] = later(tw[ta[t]], tw[tb[t]]); break;
    default: tw[t] = 0;
  }
  for (size_t i = 1; i <= nf; i++) {
    u32 w = later(tw[fl[i]], tw[frh[i]]), by = (u32)i; u64 q = fp[i]; int64_t n = pool[q++];
    const char *r = rules[fr[i]] ? rules[fr[i]] : "";
    if (!strcmp(r, "nat")) { const char **ts = natThms(constname(head(fl[i]))); for (; ts && *ts; ts++) { char b[128]; snprintf(b, sizeof b, "ImplAux.NatOp.%s", *ts); w = later(w, dclOf(b)); } }
    u64 a = q + n; int64_t m = pool[a++]; while (m--) w = later(w, tw[pool[a++]]);
    for (; n--; q++) { u32 x = pool[q] > 0 ? fw[pool[q]] : tw[-pool[q]]; if (x && (!w || dc[x - 1].seq > dc[w - 1].seq)) { w = x; if (pool[q] > 0) by = fo[pool[q]]; } }
    fw[i] = w; fo[i] = by;
  }
  for (size_t k = 0; k < ndc; k++) {
    Dcl *d = &dc[k]; u32 w = later(tw[d->ty], d->v ? tw[d->v] : 0), by = 0;
    for (char *s = d->roots; *s; ) {
      if (*s == '=') { w = later(w, tw[strtoul(s + 1, &s, 10)]); continue; }
      if (*s < '0' || *s > '9') { s++; continue; }
      u32 i = strtoul(s, &s, 10), x = fw[i]; if (x && (!w || dc[x - 1].seq > dc[w - 1].seq)) { w = x; by = fo[i]; }
    }
    if (!w || dc[w - 1].seq < d->seq) continue;
    fprintf(o, "%s\t%s\tcircular: it rests on %s, which %s", mod, d->name, dc[w - 1].name, dc[w - 1].seq == d->seq ? "is itself" : "comes after it");
    if (by) { fprintf(o, " (fact %u, rule %s", by, rules[fr[by]] ? rules[fr[by]] : "?"); if (tk[head(fl[by])] == CONST) fprintf(o, " of %s", constname(head(fl[by]))); fprintf(o, ")"); }
    fputc('\n', o);
  }
  /* (i "S" ind NP NI ("c" ...) REC): the model makes a structure's value from its constructor's type. The constructors of the types that it
     has itself (more than one, or indices, or recursive) can be left out if nothing names them */
  for (size_t k = 0; k < ni; k++) {
    char *s = strchr(il[k].s, '"'), *name, *c; if (!s) continue;
    s = quoted(s, &name); while (*s == ' ') s++; if (strncmp(s, "ind ", 4)) continue;
    s += 4; strtol(s, &s, 10); long idx = strtol(s, &s, 10); s = strchr(s, '('); if (!s) continue;
    char *cs[2] = {NULL, NULL}; int n = 0; s++;
    while (*s && *s != ')') { if (*s == '"') { s = quoted(s, &c); if (n < 2) cs[n] = c; n++; } else s++; }
    long rec = *s ? strtol(s + 1, NULL, 10) : 0;
    if (n == 1 && idx == 0 && rec == 0 && !dclOf(cs[0])) fprintf(o, "%s\t%s\ta structure without its constructor %s\n", mod, name, cs[0]);
  }
}

/* ---- the names of variables. The kernel (Sem_Cert.var_name) calls a variable by its number alone; only a binder that a substitution has
   renamed (RENAME_TOP in term.c) gets the number of variables around it that its type names with the same number, too. A rule that closes a
   variable x : A takes x \<in> elts A from the hypotheses and generalizes x. That fails if A names x (another variable of this number), or if
   what is under it has a hypothesis about an x of another type. Reading variables by position, the code checker sees nothing of it.
   A class: the variables of one name and one type, types compared as the kernel's terms are (proofs are 0, bound variables by position,
   a let's variable is its value). For a term the classes free in it, their types' too (Sem_Cert.free_var_nodes); for a fact those of its
   sides and of what it rests on, without those closed. Sets are kept once each. */
#define RENAMED (-(1 << 30))
typedef struct { int64_t x; int depth; u32 ty, v, next; u64 h; bool told; } Cls;   /* v: the first of its variables */
static Cls *cl; static size_t ncl, capcl; static u32 *clh; static size_t hcl;   /* 1.. */
typedef struct { u32 at, n; u64 h; } Set;
static Set *st; static size_t nst, capst; static u32 *sth; static size_t hst; static u32 *sp_; static size_t nsp, capsp;   /* set 0: the empty one */
static u32 *vc, *ts, *fs_, *tbad, *fbad; static u64 *th; static size_t capnt, capnf; static long unsure;
static struct { u32 a, b, c; } *uc; enum { UC = 1 << 20 };
static u32 mkset(const u32 *v, u32 n) {   /* v: in order, each once */
  if (!n) return 0;
  u64 h = n; for (u32 k = 0; k < n; k++) h = mix(h, v[k]);
  if (2 * (nst + 1) > hst) {
    hst = hst ? 2 * hst : 1 << 16; sth = xr(sth, 4 * hst); memset(sth, 0, 4 * hst);
    for (size_t k = 1; k < nst; k++) { size_t j = st[k].h & (hst - 1); while (sth[j]) j = (j + 1) & (hst - 1); sth[j] = (u32)k; }
  }
  size_t j = h & (hst - 1);
  for (; sth[j]; j = (j + 1) & (hst - 1)) { Set *s = &st[sth[j]]; if (s->h == h && s->n == n && !memcmp(sp_ + s->at, v, 4 * n)) return sth[j]; }
  if (nst + 1 > capst) { capst = capst ? 2 * capst : 1 << 15; st = xr(st, capst * sizeof *st); }
  size_t old = v >= sp_ && v < sp_ + nsp ? (size_t)(v - sp_) + 1 : 0;
  if (nsp + n > capsp) { capsp = 2 * capsp + n + 65536; sp_ = xr(sp_, 4 * capsp); if (old) v = sp_ + old - 1; }
  if (nsp + n > UINT32_MAX) { fprintf(stderr, "too many sets of variables\n"); exit(1); }
  memmove(sp_ + nsp, v, 4 * n); st[nst] = (Set){(u32)nsp, n, h}; nsp += n; sth[j] = (u32)nst; return (u32)nst++;
}
static u32 *tmp; static size_t captmp;
static u32 both(u32 a, u32 b) {
  if (a == b || !b) return a; if (!a) return b; if (a > b) { u32 c = a; a = b; b = c; }
  size_t k = mix(a, b) & (UC - 1); if (uc[k].a == a && uc[k].b == b) return uc[k].c;
  u32 na = st[a].n, nb = st[b].n, *x = sp_ + st[a].at, *y = sp_ + st[b].at, i = 0, j = 0, n = 0;
  if (na + nb > captmp) { captmp = 2 * (na + nb); tmp = xr(tmp, 4 * captmp); }
  while (i < na || j < nb) { if (j == nb || (i < na && x[i] < y[j])) tmp[n++] = x[i++]; else { if (i < na && x[i] == y[j]) i++; tmp[n++] = y[j++]; } }
  u32 c = mkset(tmp, n); uc[k].a = a; uc[k].b = b; uc[k].c = c; return c;
}
static bool samename(u32 a, u32 b) { return cl[a].x == cl[b].x && cl[a].depth == cl[b].depth; }
static u32 without(u32 s, u32 c) {
  u32 n = st[s].n, *x = sp_ + st[s].at, m = 0;
  if (n > captmp) { captmp = 2 * n; tmp = xr(tmp, 4 * captmp); }
  for (u32 k = 0; k < n; k++) if (!samename(x[k], c)) tmp[m++] = x[k];
  return m == n ? s : mkset(tmp, m);
}
static u32 minus(u32 s, u32 r) {
  if (s == r || !s) return 0; if (!r) return s;
  u32 n = st[s].n, m = 0, j = 0, *x = sp_ + st[s].at, *y = sp_ + st[r].at, k = st[r].n;
  if (n > captmp) { captmp = 2 * n; tmp = xr(tmp, 4 * captmp); }
  for (u32 i = 0; i < n; i++) { while (j < k && y[j] < x[i]) j++; if (j == k || y[j] != x[i]) tmp[m++] = x[i]; }
  return m == n ? s : mkset(tmp, m);
}
/* a class of s with c's name, not c itself; 0 if none */
static u32 other(u32 s, u32 c) { for (u32 k = 0; k < st[s].n; k++) { u32 d = sp_[st[s].at + k]; if (d != c && samename(c, d)) return d; } return 0; }
static u32 named(u32 s, u32 c) { for (u32 k = 0; k < st[s].n; k++) { u32 d = sp_[st[s].at + k]; if (samename(c, d)) return d; } return 0; }

/* two types the same as terms of the kernel; env: the binders passed on both sides */
typedef struct { int64_t x, y; } Pr;   /* id: the binders passed have the same numbers on both sides */
static Pr env[4096]; static long budget;
static struct { u32 a, b; } *sc;   /* pairs found the same under binders of the same numbers: so they are anywhere */
static bool same0(u32 a, u32 b, int n, bool id);
static bool same(u32 a, u32 b, int n, bool id) {
  if (!id) return same0(a, b, n, id);
  size_t k = mix(a, b) & (UC - 1); if (a == b || (sc[k].a == a && sc[k].b == b)) return true;
  if (!same0(a, b, n, id)) return false;
  sc[k].a = a; sc[k].b = b; return true;
}
static bool same0(u32 a, u32 b, int n, bool id) {
  if (tproof[a] || tproof[b]) return tproof[a] && tproof[b];
  if (budget-- <= 0) { unsure++; return true; }
  for (u32 *t = &a;; t = &b) { while (tk[*t] == VARV) { bool bd = false; for (int k = n; k-- > 0 && !bd;) bd = (t == &a ? env[k].x : env[k].y) == vid[*t]; if (bd) break; *t = tb[*t]; } if (t == &b) break; }
  if (isvar(a) && isvar(b)) { for (int k = n; k-- > 0;) if (env[k].x == vid[a] || env[k].y == vid[b]) return env[k].x == vid[a] && env[k].y == vid[b]; return vid[a] == vid[b]; }
  if (tk[a] != tk[b] || th[a] != th[b]) return false;
  switch (tk[a]) {
    case SORT: case CONST: case LIT: return lx[a] == lx[b];
    case APP: return same(ta[a], ta[b], n, id) && same(tb[a], tb[b], n, id);
    case PROJ: return tb[a] == tb[b] && same(ta[a], ta[b], n, id);
    case LAM: case PI: case LET: {
      u32 v = ta[a], w = ta[b]; bool let = tk[a] == LET && tk[v] == VARV && tk[w] == VARV;
      if (!same(let ? tb[v] : ta[v], let ? tb[w] : ta[w], n, id)) return false;
      if (n == 4096) { unsure++; return true; }
      env[n].x = vid[v]; env[n].y = vid[w]; return same(tb[a], tb[b], n + 1, id && vid[v] == vid[w]); }
  }
  return false;
}
static u32 classOf(u32 v) {
  int64_t x = vid[v]; u32 ty = ta[v], s = ts[ty]; int depth = 0;
  if (x <= RENAMED) for (u32 k = 0; k < st[s].n; k++) { Cls *c = &cl[sp_[st[s].at + k]]; if (c->x == x && c->depth >= depth) depth = c->depth + 1; }
  u64 h = mix(mix((u64)x, depth), th[ty]);
  if (2 * (ncl + 1) > hcl) {
    hcl = hcl ? 2 * hcl : 1 << 14; clh = xr(clh, 4 * hcl); memset(clh, 0, 4 * hcl);
    for (size_t k = 1; k < ncl; k++) { size_t j = cl[k].h & (hcl - 1); cl[k].next = clh[j]; clh[j] = (u32)k; }
  }
  for (u32 c = clh[h & (hcl - 1)]; c; c = cl[c].next) if (cl[c].h == h && cl[c].x == x && cl[c].depth == depth) { budget = 20000000; if (same(cl[c].ty, ty, 0, true)) return c; }
  if (ncl + 1 > capcl) { capcl = capcl ? 2 * capcl : 1 << 14; cl = xr(cl, capcl * sizeof *cl); }
  cl[ncl] = (Cls){x, depth, ty, v, clh[h & (hcl - 1)], h, false}; clh[h & (hcl - 1)] = (u32)ncl; return (u32)ncl++;
}
/* closing v over what has the hypotheses s: 0, or the class that is taken for v's */
static u32 clash(u32 v, u32 s) { if (tk[v] != VAR) return 0; u32 c = vc[v], d = named(ts[ta[v]], c); return d ? d : other(s, c); }
static u32 shut(u32 v, u32 s) { return tk[v] == VAR ? both(ts[ta[v]], without(s, vc[v])) : s; }
static void show(FILE *o, u32 t, int d) {
  if (tproof[t]) { fputs("(a proof)", o); return; }
  if (!d) { fputs("..", o); return; }
  switch (tk[t]) {
    case SORT: fputs("Sort", o); break; case CONST: fputs(cname[ta[t]], o); break; case LIT: fputs("(a number)", o); break;
    case VAR: case VARV: fprintf(o, "x%lld", (long long)vid[t]); break;
    case APP: fputc('(', o); show(o, ta[t], d - 1); fputc(' ', o); show(o, tb[t], d - 1); fputc(')', o); break;
    case PROJ: show(o, ta[t], d - 1); fprintf(o, ".%u", tb[t]); break;
    default: fprintf(o, "%s x%lld : ", tk[t] == LAM ? "(fun" : tk[t] == PI ? "(forall" : "(let", (long long)vid[ta[t]]); show(o, ta[ta[t]], d - 1); fputs(", ", o); show(o, tb[t], d - 1); fputc(')', o);
  }
}
static u32 (*bw)[3]; static size_t nbw, capbw;   /* for each clash found: the variable, the other one's class, the fact (0: inside a term) */
static u32 newbad(u32 v, u32 c) { if (nbw == capbw) { capbw = capbw ? 2 * capbw : 256; bw = xr(bw, capbw * sizeof *bw); } bw[nbw][0] = v; bw[nbw][1] = c; bw[nbw][2] = 0; return (u32)nbw++; }
static void names(FILE *o, FILE *gaps, const char *mod) {
  if (!uc) { uc = xr(NULL, UC * sizeof *uc); sc = xr(NULL, UC * sizeof *sc); }
  memset(uc, 0, UC * sizeof *uc); memset(sc, 0, UC * sizeof *sc);
  if (capnt < capt) { vc = xr(vc, 4 * capt); ts = xr(ts, 4 * capt); tbad = xr(tbad, 4 * capt); th = xr(th, 8 * capt); capnt = capt; }
  if (capnf < capf) { fs_ = xr(fs_, 4 * capf); fbad = xr(fbad, 4 * capf); capnf = capf; }
  if (!capst) { capst = 1 << 15; st = xr(st, capst * sizeof *st); } if (!capcl) { capcl = 1 << 14; cl = xr(cl, capcl * sizeof *cl); }
  if (hst) memset(sth, 0, 4 * hst); if (hcl) memset(clh, 0, 4 * hcl);
  memset(&st[0], 0, sizeof *st); memset(&cl[0], 0, sizeof *cl); nst = ncl = nbw = 1; nsp = 0; if (!capbw) { capbw = 256; bw = xr(bw, capbw * sizeof *bw); }
  for (u32 t = 1; t <= nt; t++) {
    u32 a = ta[t], b = tb[t]; vc[t] = tbad[t] = ts[t] = 0;
    switch (tk[t]) {
      case SORT: case CONST: case LIT: th[t] = lx[t]; break;
      case VAR: th[t] = 5; ts[t] = ts[a]; tbad[t] = tbad[a]; break;
      case VARV: th[t] = 5; ts[t] = both(ts[a], ts[b]); tbad[t] = tbad[a] ? tbad[a] : tbad[b]; break;
      case APP: th[t] = mix(mix(11, th[a]), th[b]); ts[t] = both(ts[a], ts[b]); tbad[t] = tbad[a] ? tbad[a] : tbad[b]; break;
      case PROJ: th[t] = mix(mix(13, th[a]), b); ts[t] = ts[a]; tbad[t] = tbad[a]; break;
      default: th[t] = mix(mix(17 + tk[t], tk[t] == LET && tk[a] == VARV ? th[tb[a]] : th[ta[a]]), th[b]);
        ts[t] = tk[a] == VAR ? shut(a, ts[b]) : both(ts[a], ts[b]); tbad[t] = tbad[a] ? tbad[a] : tbad[b];
        if (tk[a] == VAR && cl[vc[a]].depth && !cl[vc[a]].told) { fprintf(gaps, "%s\trenamed variable that its type names\t\t%u\t%lld, told apart by the kernel\n", mod, a, (long long)vid[a]); cl[vc[a]].told = true; }
        if (!tbad[t]) { u32 c = clash(a, ts[b]); if (c) tbad[t] = newbad(a, c); }
    }
    if (tproof[t]) th[t] = 3;
    /* a variable's hash is 5, that of a let's too, though it is read as its value: so what a let's variable is in is not compared by hash */
    if (tk[t] == VAR) { u32 c = vc[t] = classOf(t); ts[t] = both(ts[t], mkset(&c, 1)); }
  }
  for (u32 i = 1; i <= nf; i++) {
    const char *r = rules[fr[i]]; u64 q = fp[i]; int64_t n = pool[q++]; int64_t *P = pool + q, m = pool[q + n], *A = pool + q + n + 1;
    u32 t = fl[i], s = 0, bad = 0;
    /* the hypotheses come in with typings: of a variable, of all in a term that is inferred. An equation has none by what it says */
    if (!fk[i] && (fr[i] == rinfer || fr[i] == rinferu || !strcmp(r, "var"))) s = ts[t];
#define HY(k) (P[k] > 0 ? fs_[P[k]] : 0)
#define SAYS(k) (P[k] > 0 ? both(ts[fl[P[k]]], ts[frh[P[k]]]) : ts[-P[k]])
#define CLOSE(v_, k_) do { u32 v = (v_), h = HY(k_), c = clash(v, both(h, SAYS(k_))); if (c && !bad) bad = newbad(v, c); s = both(s, shut(v, h)); done |= 1ull << (k_); } while (0)
    for (int64_t k = 0; k < n && !bad; k++) if (P[k] > 0) bad = fbad[P[k]];
    u64 done = 0;
    if (!fk[i] && fr[i] != rinfer && fr[i] != rinferu && (tk[t] == LAM || tk[t] == PI)) {
      if (!strcmp(r, "lam")) for (int64_t k = 0; k < n && k < 2; k++) CLOSE(ta[t], k);
      if (!strcmp(r, "pi")) for (int64_t k = 2; k < n && k < 4; k++) CLOSE(ta[t], k);
    }
    if (!strcmp(r, "binder") && n > 1 && m) CLOSE((u32)A[0], 1);
    else if (!strcmp(r, "eta") && n > 2 && m) CLOSE((u32)A[0], 2);
    else if (!strcmp(r, "subPi") && n > 1 && m) CLOSE((u32)A[0], 1);
    else if ((!strcmp(r, "stageEq") || !strcmp(r, "subStage")) && m && n > m) {   /* the fields' facts, each under the variables of those before it */
      u32 h = 0, says = 0; for (int64_t k = m; k-- > 0;) { u32 v = (u32)A[k], c = clash(v, both(h, says)); if (c && !bad) bad = newbad(v, c); h = both(shut(v, h), HY(n - m + k)); says = both(shut(v, says), SAYS(n - m + k)); }
      s = both(s, h); n -= m;
    }
    if (!fk[i] && (fr[i] == rinfer || fr[i] == rinferu)) {   /* its premises type terms in t, whose variables are free in t or closed by its binders */
      for (int64_t k = 0; k < n; k++) if (HY(k)) {
        u32 u = ts[fl[P[k]]], e = minus(HY(k), u);
        for (u32 j = 0; j < st[e].n && !bad; j++) { u32 c = sp_[st[e].at + j], d = other(u, c); if (d) bad = newbad(cl[d].v, c); }
        s = both(s, e);
      }
      if (!bad) bad = tbad[t];
    } else for (int64_t k = 0; k < n; k++) if (k > 63 || !(done >> k & 1)) s = both(s, HY(k));
    if (bad && !bw[bad][2]) bw[bad][2] = i;
    fs_[i] = s; fbad[i] = bad;
  }
  for (size_t k = 0; k < ndc; k++) {
    u32 bad = 0, by = 0;
    for (char *s = dc[k].roots; *s && !bad; ) { if (*s == '=') { strtoul(s + 1, &s, 10); continue; } if (*s < '0' || *s > '9') { s++; continue; } by = strtoul(s, &s, 10); bad = fbad[by]; }
    if (!bad) continue;
    u32 v = bw[bad][0], c = bw[bad][1];
    fprintf(o, "%s\t%s\ttwo variables of number %lld, which the kernel takes for one: of type ", mod, dc[k].name, (long long)vid[v]); show(o, ta[v], 6);
    fprintf(o, named(ts[ta[v]], vc[v]) ? ", which names one of type " : ", and one of type "); show(o, cl[c].ty, 6); fprintf(o, " (fact %u, rule %s)\n", bw[bad][2], rules[fr[bw[bad][2]]]);
  }
}

static char **tgt; static int ntgt; static int *tcnt;
static int cmps(const void *a, const void *b) { return strcmp(*(char *const *)a, *(char *const *)b); }
static int target(const char *s) { char **r = bsearch(&s, tgt, ntgt, sizeof *tgt, cmps); return r ? (int)(r - tgt) : -1; }
static int *tof; /* by constant's number */
static int *hit, nhit;   /* the targets counted */
static void count(int k) { if (!tcnt[k]++) hit[nhit++] = k; }
static int cmpi(const void *a, const void *b) { return *(const int *)a - *(const int *)b; }
static void reach(u32 r) {   /* the targets in r's graph, proofs entered, counted in tcnt */
  if (capm < capt) { mark = xr(mark, 4 * capt); memset(mark, 0, 4 * capt); capm = capt; markn = 0; }
  markn++; size_t sp = 0; push(&sp, r);
  while (sp) {
    u32 t = stk[--sp]; if (mark[t] == markn) continue; mark[t] = markn;
    switch (tk[t]) {
      case CONST: if (tof[ta[t]] >= 0) count(tof[ta[t]]); break;
      case VAR: push(&sp, ta[t]); break;
      case PROJ: push(&sp, ta[t]); break;
      case VARV: case APP: case LAM: case PI: case LET: push(&sp, ta[t]); push(&sp, tb[t]); break;
    }
  }
}

int main(int argc, char **argv) {
  FILE *uo = NULL;
  if (argc == 4) {
    FILE *f = fopen(argv[3], "rb"); if (!f) { perror(argv[3]); return 1; } char l[8192];
    while (fgets(l, sizeof l, f)) { l[strcspn(l, "\r\n")] = 0; if (l[0]) { tgt = xr(tgt, (ntgt + 1) * sizeof *tgt); tgt[ntgt++] = strdup(l); } }
    fclose(f); qsort(tgt, ntgt, sizeof *tgt, cmps); tcnt = calloc(2 * ntgt, sizeof *tcnt); hit = calloc(ntgt, sizeof *hit);
    snprintf(l, sizeof l, "%s.use.tsv", argv[1]); uo = fopen(l, "wb"); if (!uo) { perror(l); return 1; } argc = 3;
  }
  if (argc != 3) { fprintf(stderr, "scan OUTPREFIX LIST\n"); return 2; }
  char path[4096], fn[4200]; FILE *o[5]; const char *sfx[5] = {"mod", "decl", "rule", "gap", "wrong"};
  /* with NAMES or CONSTS only that table is written: the others may be there from the scan before; a bad file is named on stderr */
  bool all = !uo && !getenv("CONSTS"); for (int k = 0; k < 5; k++) o[k] = stderr;
  if (all) for (int k = 0; k < 5; k++) { snprintf(fn, sizeof fn, "%s.%s.tsv", argv[1], sfx[k]); o[k] = fopen(fn, "wb"); if (!o[k]) { perror(fn); return 1; } }
  if (all) {
  fprintf(o[0], "module\tbytes\tterms\tfacts\tdecls\tmaxtree\tinfer_gap\tiota_fallback\tnat_fallback\tno_rule\tmissing\tlet_facts\trule\n");
  fprintf(o[1], "module\tdecl\tkind\tprop\ttype_tree\ttype_graph\tvalue_tree\tvalue_graph\tlocal_defs\tshared_size\n");
  fprintf(o[2], "module\tkind\trule\tcount\n");
  fprintf(o[3], "module\twhat\tfact\tterm\tdetail\n");
  fprintf(o[4], "module\tdecl\twhat\n");
  }
  FILE *co = NULL; if (getenv("CONSTS")) { snprintf(fn, sizeof fn, "%s.const.tsv", argv[1]); co = fopen(fn, "wb"); if (!co) { perror(fn); return 1; } }
  FILE *lst = fopen(argv[2], "rb"); if (!lst) { perror(argv[2]); return 1; }
  while (fgets(path, sizeof path, lst)) {
    path[strcspn(path, "\r\n")] = 0; if (!path[0]) continue;
    FILE *f = fopen(path, "rb"); if (!f) { perror(path); continue; }
    fseeko(f, 0, SEEK_END); N = ftello(f); fseeko(f, 0, SEEK_SET);
    B = xr(B, N + 16); if (fread(B, 1, N, f) != N) { fprintf(stderr, "short read %s\n", path); fclose(f); continue; } fclose(f);
    char mod[2048]; const char *b = strrchr(path, '/'); snprintf(mod, sizeof mod, "%s", b ? b + 1 : path);
    char *x = strstr(mod, ".deriv"); if (x) *x = 0; x = strstr(mod, ".impl"); if (x && !x[5]) *x = 0;
    if (N < 6 || memcmp(B, "\xFFMLCB3", 6)) { fprintf(stderr, "not MLCB3: %s\n", path); fprintf(o[0], "%s\tnot MLCB3\n", mod); continue; }
    nt = nf = npool = 0; for (size_t k = 0; k < ncname; k++) free(cname[k]); ncname = 0; nrules = 0; memset(rules, 0, sizeof rules); rinfer = rinferu = rconv = rtyconv = -1;
    Line *dl = NULL, *il = NULL; size_t nd = 0, cd = 0, ni = 0, ci = 0; int bad = 0; char rule[128] = "-";
    size_t p = 0;
    while (p < N) {
      unsigned char t = B[p++];
      if (t == 0xFF) p += 5;
      else if (t == 1) { u64 c = rv(&p), n = rv(&p); if (c >= 1024) { bad = 1; break; } rules[c] = xr(NULL, n + 1); memcpy(rules[c], B + p, n); rules[c][n] = 0; p += n; if ((int)c >= nrules) nrules = c + 1; }
      else if (t == 2) { u64 n = rv(&p);
        /* (m "rule" version): the rule for the levels, only as the first record */
        if (n > 3 && !memcmp(B + p, "(m ", 3)) {
          char s[128], nm[64]; int v, e = 0; snprintf(s, sizeof s, "%.*s", (int)n, (char *)B + p);
          if (B[6] != 2 || p > 16 || rule[0] != '-' || n >= sizeof s || sscanf(s, "(m \"%63[a-z0-9-]\" %d)%n", nm, &v, &e) != 2 || (u64)e != n || v < 1 || snprintf(rule, sizeof rule, "(m \"%s\" %d)", nm, v) < 0 || strcmp(rule, s)) { fprintf(stderr, "%s: a wrong or second entry of the rule for the levels, or not the first record\n", mod); bad = 2; break; }
          snprintf(rule, sizeof rule, "%s %d", nm, v);
        }
        else if (n > 3 && B[p] == '(' && B[p + 1] == 'd') { if (nd == cd) { cd = cd ? 2 * cd : 1024; dl = xr(dl, cd * sizeof *dl); } dl[nd].s = xr(NULL, n + 1); memcpy(dl[nd].s, B + p, n); dl[nd].s[n] = 0; dl[nd++].n = n; }
        else if (all && n > 3 && B[p] == '(' && B[p + 1] == 'i') { if (ni == ci) { ci = ci ? 2 * ci : 256; il = xr(il, ci * sizeof *il); } il[ni].s = xr(NULL, n + 1); memcpy(il[ni].s, B + p, n); il[ni].s[n] = 0; il[ni++].n = n; }
        p += n; }
      else if (t == 0x20) { u64 d = rv(&p); tproof[nt - d] = 1; }
      else if (t == 0x21) { rv(&p); }
      else if (t >= 16 && t <= 25) {
        need_t(); u32 i = ++nt; tk[i] = t - 16; tproof[i] = 0; ta[i] = tb[i] = 0; own[i] = okat[i] = 0;
        switch (t - 16) {
          case SORT: lx[i] = mix(1, rv(&p)); break;
          case CONST: { u64 n = rv(&p); if (ncname == capc) { capc = capc ? 2 * capc : 65536; cname = xr(cname, capc * sizeof *cname); } char *s = xr(NULL, n + 1); memcpy(s, B + p, n); s[n] = 0; p += n; cname[ncname] = s; ta[i] = ncname++; u64 m = rv(&p); lx[i] = mix(hashs(s, n), m); while (m--) lx[i] = mix(lx[i], rv(&p)); break; }
          case VAR: vid[i] = rz(&p); ta[i] = i - rv(&p); break;
          case VARV: vid[i] = rz(&p); ta[i] = i - rv(&p); tb[i] = i - rv(&p); break;
          case APP: case LAM: case PI: case LET: ta[i] = i - rv(&p); tb[i] = i - rv(&p); break;
          case LIT: { u64 n = rv(&p); lx[i] = hashs((char *)B + p, n); p += n; break; }
          case PROJ: { u64 n = rv(&p); if (co) fprintf(co, "%s\t%.*s\n", mod, (int)n, (char *)B + p); lx[i] = hashs((char *)B + p, n); p += n; tb[i] = (u32)rz(&p); ta[i] = i - rv(&p); break; }
        }
      }
      else if (t == 0x30 || t == 0x31) {
        need_f(); u32 i = ++nf; fk[i] = t == 0x30; fr[i] = rv(&p); fl[i] = rv(&p); frh[i] = fl[i] + rz(&p);
        u64 n = rv(&p); if (npool + n + 1 > cappool) { cappool = cappool ? 2 * cappool + n : (1 << 20) + n; pool = xr(pool, 8 * cappool); }
        fp[i] = npool; pool[npool++] = n;
        while (n--) { u64 d = rv(&p); if (!d) { int64_t e = rz(&p); pool[npool++] = -((int64_t)fl[i] + e); } else pool[npool++] = (int64_t)i - (int64_t)d; }
        n = rv(&p); if (npool + n + 1 > cappool) { cappool = 2 * cappool + n; pool = xr(pool, 8 * cappool); }
        pool[npool++] = n; while (n--) pool[npool++] = (int64_t)fl[i] + rz(&p);
        n = rv(&p); while (n--) rz(&p);
      }
      else { fprintf(stderr, "%s: unknown record %d at %zu\n", mod, t, p - 1); bad = 1; break; }
    }
    if (bad) { fprintf(o[0], "%s\t%s\n", mod, bad == 2 ? "the rule for the levels: a wrong or second entry, or not the first record" : "bad"); continue; }
    if (co) for (int k = 0; natop_table[k].op; k++) {
      bool used = false; for (u32 i = 1; i <= nf && !used; i++) used = rules[fr[i]] && !strcmp(rules[fr[i]], "nat") && !strcmp(constname(head(fl[i])), natop_table[k].op);
      if (used) { for (const char **ts = natop_table[k].thms; *ts; ts++) fprintf(co, "%s\tImplAux.NatOp.%s\n", mod, *ts); fprintf(co, "%s\t%s\tnat\n", mod, natop_table[k].op); }
    }
    if (co) {   /* what a checker needs without a name: Nat for a literal; that a type grows with its level (rule subStage without premises) */
      bool lit = false; for (u32 i = 1; i <= nt && !lit; i++) lit = tk[i] == LIT; if (lit) fprintf(co, "%s\tNat\tliteral\n", mod);
      const char *g = NULL; for (u32 i = 1; i <= nf; i++) if (!pool[fp[i]] && rules[fr[i]] && !strcmp(rules[fr[i]], "subStage") && (!g || strcmp(g, constname(fl[i])))) { g = constname(fl[i]); if (*g) fprintf(co, "%s\t%s\tgrows\n", mod, g); }
    }
    if (co) { qsort(cname, ncname, sizeof *cname, cmps); for (size_t k = 0; k < ncname; k++) if (!k || strcmp(cname[k], cname[k - 1])) fprintf(co, "%s\t%s\n", mod, cname[k]); for (size_t k = 0; k < nd; k++) free(dl[k].s); free(dl); for (int c = 0; c < nrules; c++) free(rules[c]); continue; }
    if (uo) {
      int any = 0, rc = -1; tof = xr(tof, (ncname + 1) * sizeof *tof);
      for (size_t k = 0; k < ncname; k++) any |= (tof[k] = target(cname[k])) >= 0;
      for (int c = 0; c < nrules; c++) if (rules[c] && !strcmp(rules[c], "const")) rc = c;
      if (any) {
        for (size_t t = 1; t <= nt; t++) if (tk[t] == CONST && tof[ta[t]] >= 0) count(tof[ta[t]]);
        for (size_t i = 1; i <= nf; i++) if (!fk[i] && fr[i] == rc && tk[fl[i]] == CONST && tof[ta[fl[i]]] >= 0) tcnt[ntgt + tof[ta[fl[i]]]]++;
        qsort(hit, nhit, sizeof *hit, cmpi);
        for (int h = 0; h < nhit; h++) { int k = hit[h]; fprintf(uo, "derivation\t%s\t%s\t%d\t%d\n", tgt[k], mod, tcnt[k], tcnt[ntgt + k]); tcnt[k] = tcnt[ntgt + k] = 0; } nhit = 0;
      }
      if (getenv("DERIVATIONS_ONLY")) any = 0;   /* the derivations' lines only */
      for (size_t k = 0; k < nd; k++) {
        char *s = strchr(dl[k].s, '"'), *e = s ? s + 1 : NULL; if (!s || !any) { free(dl[k].s); continue; }
        while (*e && *e != '"') { if (*e == '\\') e++; e++; }
        char *name = s + 1; *e = 0; char *q = e + 1; while (*q == ' ') q++; char *kind = q; while (*q && *q != ' ') q++; *q++ = 0;
        q = strchr(q, '('); while (*q && *q != ')') { if (*q == '"') { q++; while (*q && *q != '"') { if (*q == '\\') q++; q++; } } q++; } q++;
        u32 w[2]; w[0] = strtoul(q, &q, 10); w[1] = 0; while (*q == ' ') q++; if (*q >= '0' && *q <= '9') w[1] = strtoul(q, &q, 10);
        for (int j = 0; j < 2; j++) if (w[j] && !(j && tproof[w[1]] && getenv("NOPROOFVALUE"))) { reach(w[j]);
          qsort(hit, nhit, sizeof *hit, cmpi);
          for (int h = 0; h < nhit; h++) { int m = hit[h]; if (strcmp(tgt[m], name)) fprintf(uo, "term\t%s\t%s\t%s\t%s\t%d\t%s\t%d\n", tgt[m], mod, name, kind, w[1] && tproof[w[1]], j ? "value" : "type", tcnt[m]); tcnt[m] = 0; } nhit = 0; }
        free(dl[k].s);
      }
      free(dl); for (int c = 0; c < nrules; c++) free(rules[c]); fflush(uo); continue;
    }
    for (int c = 0; c < nrules; c++) if (rules[c]) { if (!strcmp(rules[c], "infer")) rinfer = c; if (!strcmp(rules[c], "inferu")) rinferu = c;
      if (!strcmp(rules[c], "conv")) rconv = c; if (!strcmp(rules[c], "tyconv")) rtyconv = c; }
    for (int c = 0; c < nrules; c++) if (!rules[c]) rules[c] = strdup("");
    order(o[4], mod, dl, nd, il, ni); names(o[4], o[3], mod); for (size_t k = 0; k < ni; k++) free(il[k].s); free(il);
    sizes();
    static u64 cnt[2][1024]; memset(cnt, 0, sizeof cnt);
    for (u32 i = 1; i <= nf; i++) { cnt[fk[i]][fr[i]]++;
      if (!fk[i] && fr[i] != rinfer && fr[i] != rinferu && fr[i] != rconv && fr[i] != rtyconv && !own[fl[i]]) own[fl[i]] = i; }
    u64 g = 0, gi = 0, gn = 0, gr = 0, gm = 0, gl = 0;
    for (u32 i = 1; i <= nf; i++) {
      const char *r = rules[fr[i]];
      if (!strcmp(r, "missing")) { if (gm++ < 40) fprintf(o[3], "%s\tmissing\t%u\t%u\t%s\n", mod, i, fl[i], constname(head(fl[i]))); continue; }
      if (fk[i] && !in(r, eqrules)) { if (gr++ < 40) fprintf(o[3], "%s\tno rule\t%u\t%u\te %s\n", mod, i, fl[i], r); }
      if (!fk[i] && !in(r, tyrules)) { if (gr++ < 40) fprintf(o[3], "%s\tno rule\t%u\t%u\ty %s\n", mod, i, fl[i], r); }
      if (!fk[i] && fr[i] == rinfer) {
        ngv = 0; give(i); u32 t = gap(i, fl[i]);
        if (t) { if (g++ < 40) fprintf(o[3], "%s\tinfer\t%u\t%u\t%s\n", mod, i, t, tk[t] == LET ? "let" : tproof[t] ? "proj (proof)" : "proj"); }
      }
      if (fk[i] && !strcmp(r, "iota") && !(tproof[fl[i]] && tproof[frh[i]])) { const char *c = constname(head(fl[i])); if (!in(c, recs)) { if (gi++ < 40) fprintf(o[3], "%s\tiota\t%u\t%u\t%s\n", mod, i, fl[i], c); } }
      if (fk[i] && !strcmp(r, "nat")) { const char *c = constname(head(fl[i])); if (!in(c, ops) || tk[frh[i]] != LIT) { if (gn++ < 40) fprintf(o[3], "%s\tnat\t%u\t%u\t%s\n", mod, i, fl[i], c); } }
      if (!strcmp(r, "let")) gl++;
    }
    double mx = 0;
    for (size_t k = 0; k < nd; k++) {
      /* (d "name" kind ("u" ..) ty [value] (roots) seq) */
      char *s = strchr(dl[k].s, '"'), *e = s ? s + 1 : NULL; if (!s) continue;
      while (*e && *e != '"') { if (*e == '\\') e++; e++; }
      char *name = s + 1; *e = 0; char *q = e + 1; while (*q == ' ') q++; char *kind = q; while (*q && *q != ' ') q++; *q++ = 0;
      q = strchr(q, '('); while (*q && *q != ')') { if (*q == '"') { q++; while (*q && *q != '"') { if (*q == '\\') q++; q++; } } q++; } q++;
      u32 ty = strtoul(q, &q, 10), v = 0; while (*q == ' ') q++; if (*q >= '0' && *q <= '9') v = strtoul(q, &q, 10);
      /* a proposition: the last root types the type in a sort; the statement's own mark is on the value */
      int prop = v && tproof[v];
      double a = ty ? tsz[ty] : 0, c = v && !prop ? tsz[v] : 0; if (a > mx) mx = a; if (c > mx) mx = c;
      lift_start(); if (ty) lsum += lref(ty); if (v && !prop) lsum += lref(v);
      fprintf(o[1], "%s\t%s\t%s\t%d\t%.0f\t%llu\t%.0f\t%llu\t%llu\t%.0f\n", mod, name, kind, prop, a, (unsigned long long)(ty ? graph(ty) : 0), c, (unsigned long long)(v && !prop ? graph(v) : 0), (unsigned long long)ldefs, lsum);
      free(dl[k].s);
    }
    free(dl);
    fprintf(o[0], "%s\t%zu\t%zu\t%zu\t%zu\t%.0f\t%llu\t%llu\t%llu\t%llu\t%llu\t%llu\t%s\n", mod, N, nt, nf, nd, mx,
      (unsigned long long)g, (unsigned long long)gi, (unsigned long long)gn, (unsigned long long)gr, (unsigned long long)gm, (unsigned long long)gl, rule);
    for (int k = 0; k < 2; k++) for (int c = 0; c < nrules; c++) if (cnt[k][c]) fprintf(o[2], "%s\t%s\t%s\t%llu\n", mod, k ? "e" : "y", rules[c], (unsigned long long)cnt[k][c]);
    for (int c = 0; c < nrules; c++) free(rules[c]);
    for (int k = 0; k < 5; k++) fflush(o[k]);
  }
  if (unsure) fprintf(stderr, "%ld comparisons of variables' types were given up, and taken as the same\n", unsure);
  return 0;
}
