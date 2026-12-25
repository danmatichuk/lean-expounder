/* scan: what the kernel replay (Semantic/sem_cert.ML) will meet in expounder's ordered binary
   derivations (MLCB3, format.c), read without Isabelle.

     scan OUTPREFIX LIST        LIST: one derivation path a line
     scan OUTPREFIX LIST NAMES  only where the constants of NAMES (one a line) are used, OUTPREFIX.use.tsv:
       'term' lines: by which declaration, in its type or value (proofs entered too), in how many nodes;
       'derivation' lines: a derivation's nodes naming the constant, and its facts typing it (rule const)

   OUTPREFIX.mod.tsv   per module: terms, facts, counts of what the replay has no own rule for
   OUTPREFIX.decl.tsv  per declaration: the size of its type and value as HOL terms (trees, as
                       Sem_Cert.tsize counts them, proofs 0) and as graphs
   OUTPREFIX.rule.tsv  per module and rule: how many facts
   OUTPREFIX.gap.tsv   the facts behind the counts (at most 40 of a kind in a module)
   OUTPREFIX.const.tsv with CONSTS=1: per module, the constants its derivation names (Semantic/sem_derivs.py) */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <stdbool.h>

typedef uint32_t u32; typedef uint64_t u64;
static unsigned char *B; static size_t N;
static void *xr(void *p, size_t n) { p = realloc(p, n ? n : 1); if (!p) { fprintf(stderr, "out of memory (%zu)\n", n); exit(1); } return p; }

/* terms: 1.. */
static unsigned char *tk, *tproof; static u32 *ta, *tb; static int64_t *vid; static double *tsz; static size_t nt, capt;
static u32 *own;      /* the first typing by a rule other than infer, inferu, conv, tyconv */
static u32 *okat;     /* infer_struct known to go through for the term, from this fact on */
/* facts: 1.. */
static unsigned char *fk; static unsigned short *fr; static u32 *fl, *frh; static u64 *fp; static size_t nf, capf;
static int64_t *pool; static size_t npool, cappool;   /* np, then the premises (negative: refl) */
/* constants' names by term */
static char **cname; static size_t ncname, capc;
static char *rules[1024]; static int nrules;

static u64 rv(size_t *p) { u64 x = 0; int s = 0; for (;;) { unsigned char b = B[(*p)++]; x |= (u64)(b & 127) << s; if (b < 128) return x; s += 7; } }
static int64_t rz(size_t *p) { u64 x = rv(p); return (x & 1) ? -(int64_t)(x >> 1) : (int64_t)(x >> 1); }

static void need_t(void) {
  if (nt + 2 < capt) return;
  capt = capt ? capt * 2 : 1 << 20;
  tk = xr(tk, capt); tproof = xr(tproof, capt); vid = xr(vid, 8 * capt); ta = xr(ta, 4 * capt); tb = xr(tb, 4 * capt); tsz = xr(tsz, 8 * capt);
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
  "pirr", "proj", "projT", "iota", "quot", "unit", "etaStruct", "eqn", "natLit", "thmEq", "natSucc", "nat", "sort", "levels", "subSort", "subPi", "sub", "stageEq", 0};
static const char *const tyrules[] = {"var", "sort", "const", "lit", "app", "lam", "pi", "let", "proj", "conv", "tyconv", "infer", "inferu", 0};

typedef struct { char *s; size_t n; } Line;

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
  char path[4096], fn[4200]; FILE *o[4]; const char *sfx[4] = {"mod", "decl", "rule", "gap"};
  /* with NAMES or CONSTS only that table is written: the others may be there from the scan before; a bad file is named on stderr */
  bool all = !uo && !getenv("CONSTS"); for (int k = 0; k < 4; k++) o[k] = stderr;
  if (all) for (int k = 0; k < 4; k++) { snprintf(fn, sizeof fn, "%s.%s.tsv", argv[1], sfx[k]); o[k] = fopen(fn, "wb"); if (!o[k]) { perror(fn); return 1; } }
  if (all) {
  fprintf(o[0], "module\tbytes\tterms\tfacts\tdecls\tmaxtree\tinfer_gap\tiota_fallback\tnat_fallback\tno_rule\tmissing\tlet_facts\n");
  fprintf(o[1], "module\tdecl\tkind\tprop\ttype_tree\ttype_graph\tvalue_tree\tvalue_graph\tlocal_defs\tshared_size\n");
  fprintf(o[2], "module\tkind\trule\tcount\n");
  fprintf(o[3], "module\twhat\tfact\tterm\tdetail\n");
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
    Line *dl = NULL; size_t nd = 0, cd = 0; int bad = 0;
    size_t p = 0;
    while (p < N) {
      unsigned char t = B[p++];
      if (t == 0xFF) p += 5;
      else if (t == 1) { u64 c = rv(&p), n = rv(&p); if (c >= 1024) { bad = 1; break; } rules[c] = xr(NULL, n + 1); memcpy(rules[c], B + p, n); rules[c][n] = 0; p += n; if ((int)c >= nrules) nrules = c + 1; }
      else if (t == 2) { u64 n = rv(&p); if (n > 3 && B[p] == '(' && B[p + 1] == 'd') { if (nd == cd) { cd = cd ? 2 * cd : 1024; dl = xr(dl, cd * sizeof *dl); } dl[nd].s = xr(NULL, n + 1); memcpy(dl[nd].s, B + p, n); dl[nd].s[n] = 0; dl[nd++].n = n; } p += n; }
      else if (t == 0x20) { u64 d = rv(&p); tproof[nt - d] = 1; }
      else if (t == 0x21) { rv(&p); }
      else if (t >= 16 && t <= 25) {
        need_t(); u32 i = ++nt; tk[i] = t - 16; tproof[i] = 0; ta[i] = tb[i] = 0; own[i] = okat[i] = 0;
        switch (t - 16) {
          case SORT: rv(&p); break;
          case CONST: { u64 n = rv(&p); if (ncname == capc) { capc = capc ? 2 * capc : 65536; cname = xr(cname, capc * sizeof *cname); } char *s = xr(NULL, n + 1); memcpy(s, B + p, n); s[n] = 0; p += n; cname[ncname] = s; ta[i] = ncname++; u64 m = rv(&p); while (m--) rv(&p); break; }
          case VAR: vid[i] = rz(&p); ta[i] = i - rv(&p); break;
          case VARV: vid[i] = rz(&p); ta[i] = i - rv(&p); tb[i] = i - rv(&p); break;
          case APP: case LAM: case PI: case LET: ta[i] = i - rv(&p); tb[i] = i - rv(&p); break;
          case LIT: { u64 n = rv(&p); p += n; break; }
          case PROJ: { u64 n = rv(&p); if (co) fprintf(co, "%s\t%.*s\n", mod, (int)n, (char *)B + p); p += n; tb[i] = (u32)rz(&p); ta[i] = i - rv(&p); break; }
        }
      }
      else if (t == 0x30 || t == 0x31) {
        need_f(); u32 i = ++nf; fk[i] = t == 0x30; fr[i] = rv(&p); fl[i] = rv(&p); frh[i] = fl[i] + rz(&p);
        u64 n = rv(&p); if (npool + n + 1 > cappool) { cappool = cappool ? 2 * cappool + n : (1 << 20) + n; pool = xr(pool, 8 * cappool); }
        fp[i] = npool; pool[npool++] = n;
        while (n--) { u64 d = rv(&p); if (!d) { int64_t e = rz(&p); pool[npool++] = -((int64_t)fl[i] + e); } else pool[npool++] = (int64_t)i - (int64_t)d; }
        n = rv(&p); while (n--) rz(&p); n = rv(&p); while (n--) rz(&p);
      }
      else { fprintf(stderr, "%s: unknown record %d at %zu\n", mod, t, p - 1); bad = 1; break; }
    }
    if (bad) { fprintf(o[0], "%s\tbad\n", mod); continue; }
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
    fprintf(o[0], "%s\t%zu\t%zu\t%zu\t%zu\t%.0f\t%llu\t%llu\t%llu\t%llu\t%llu\t%llu\n", mod, N, nt, nf, nd, mx,
      (unsigned long long)g, (unsigned long long)gi, (unsigned long long)gn, (unsigned long long)gr, (unsigned long long)gm, (unsigned long long)gl);
    for (int k = 0; k < 2; k++) for (int c = 0; c < nrules; c++) if (cnt[k][c]) fprintf(o[2], "%s\t%s\t%s\t%llu\n", mod, k ? "e" : "y", rules[c], (unsigned long long)cnt[k][c]);
    for (int c = 0; c < nrules; c++) free(rules[c]);
    for (int k = 0; k < 4; k++) fflush(o[k]);
  }
  return 0;
}
