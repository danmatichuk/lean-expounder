/* The bounds of the declarations' levels, from the derivations DIR/M.deriv (binary, MLCB3), the modules M in the order of
   DIR/bounds.lst: for each declaration the maximum of a number and of parameters with offsets that covers what the checkers ask
   of the levels: the sorts that typing its terms needs (T), those of its facts, and the bounds of the constants and
   facts of others that it uses, at the levels it uses them at. Written to DIR/M.bnd, a line (b "name" number ("p" k) ...)
   for each. A derivation's first record, its rule for the levels (docs/format.md), is the first line there too. Untrusted: the check fails
   where one is too small. usage: bounds DIR (tools/derivs.py does it in mode zfc)
   A constructor raises its type's bound, which declarations before it have used; and Cardinal has the bound of the
   facts that sem_card.ML takes. Both are known at the end only: the derivations are gone through again, with the bounds of the round
   before, until a round changes nothing. The files are written then, and only then. Exit code 2, with the reason, and no file: if the bounds
   still change after ROUNDS rounds (40), if a derivation names a constant that none before it declares, or if one cannot be read. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef struct { int n, c; int (*a)[2]; unsigned h; } Vec;           /* c: the number; a: parameter, offset, sorted */
static Vec *V; static int nV, cV; static int *HT; static unsigned hN = 1 << 27;
static int mk(int c, int n, int (*a)[2]) {
  unsigned h = c * 31 + n; for (int i = 0; i < n; i++) h = (h ^ a[i][0]) * 16777619u + a[i][1] * 7919;
  h = (h ^ (h >> 15)) * 2654435761u; h ^= h >> 13;
  unsigned k = h & (hN - 1);
  for (; HT[k]; k = (k + 1) & (hN - 1)) { Vec *v = &V[HT[k] - 1]; if (v->h == h && v->n == n && v->c == c && (!n || !memcmp(v->a, a, n * sizeof *a))) return HT[k] - 1; }
  if (nV == cV) V = realloc(V, (cV = cV * 2 + 1024) * sizeof *V);
  if (nV * 2 > (int)hN) { fprintf(stderr, "table full\n"); exit(2); }
  V[nV].c = c; V[nV].n = n; V[nV].h = h; V[nV].a = n ? memcpy(malloc(n * sizeof *a), a, n * sizeof *a) : NULL;
  HT[k] = nV + 1; return nV++;
}
#define MC (1 << 20)
static struct { int a, b, r; } mc[MC];
#define WIDE (1 << 18)
static int buf[WIDE][2];
static void wide(int n) { if (n > WIDE) { fprintf(stderr, "a bound with more than %d parameters\n", WIDE); exit(2); } }
static int mx(int a, int b) {
  if (a == b || b == 0) return a; if (a == 0) return b; if (a > b) { int t = a; a = b; b = t; }
  unsigned k = (a * 2654435761u ^ b * 40503u) & (MC - 1); if (mc[k].a == a && mc[k].b == b) return mc[k].r;
  int n = 0, i = 0, j = 0; Vec x = V[a], y = V[b]; wide(x.n + y.n);
  while (i < x.n || j < y.n) {
    if (j == y.n || (i < x.n && x.a[i][0] < y.a[j][0])) { memcpy(buf[n++], x.a[i++], 8); }
    else if (i == x.n || y.a[j][0] < x.a[i][0]) { memcpy(buf[n++], y.a[j++], 8); }
    else { buf[n][0] = x.a[i][0]; buf[n++][1] = x.a[i][1] > y.a[j][1] ? x.a[i][1] : y.a[j][1]; i++; j++; }
  }
  int r = mk(x.c > y.c ? x.c : y.c, n, buf); mc[k].a = a; mc[k].b = b; mc[k].r = r; return r;
}
/* names */
static char **S; static int nS, cS; static int *SH; static unsigned sN = 1 << 21;
static int str(const char *s, int n) {
  unsigned h = 2166136261u; for (int i = 0; i < n; i++) h = (h ^ (unsigned char)s[i]) * 16777619u;
  unsigned k = h & (sN - 1); for (; SH[k]; k = (k + 1) & (sN - 1)) if (!strncmp(S[SH[k] - 1], s, n) && !S[SH[k] - 1][n]) return SH[k] - 1;
  if (nS == cS) S = realloc(S, (cS = cS * 2 + 1024) * sizeof *S);
  S[nS] = malloc(n + 1); memcpy(S[nS], s, n); S[nS][n] = 0; SH[k] = nS + 1; return nS++;
}
typedef struct { int def, np, b, r; int *ps; int *fs, nfs; } Ent;   /* fs: an inductive type's facts */
 static Ent *E; static int cE;
typedef struct { char k; int a, b; } Lv; static Lv *L; static int cL;
static int *T, *F; static int cT, cF;
static int *Own, *St, *C1, *C2;   /* a term's first typing fact that is its own (+1), the declaration that went through it last, its parts (+1) */
static int *U, *R, *D;   /* U: above the level of a type's sort; R: the same of what a type's elements, applied, are; D: a variable's type */
#define GROW(p, c, i) do { if ((i) >= c) { int o = c; c = (i) * 2 + 1024; p = realloc(p, c * sizeof *p); memset(p + o, 0, (c - o) * sizeof *p); } } while (0)
static int flat(int l, int k) {
  Lv x = L[l];
  switch (x.k) { case 'z': return mk(k, 0, NULL); case 's': return flat(x.a, k + 1); case 'm': return mx(flat(x.a, k), flat(x.b, k));
    case 'p': { int a[1][2] = {{ x.a, k }}; return mk(k, 1, a); } }
  fprintf(stderr, "level %d\n", l); exit(2);
}
static int add(int b, int k) { Vec x = V[b]; for (int i = 0; i < x.n; i++) { buf[i][0] = x.a[i][0]; buf[i][1] = x.a[i][1] + k; } return mk(x.c + k, x.n, buf); }
static char *p; static void sp(void) { while (*p == ' ') p++; }
static int num(void) { sp(); int r = 0; while (*p >= '0' && *p <= '9') r = r * 10 + *p++ - '0'; return r; }
static int word(char *b) { sp(); int n = 0; while (*p && *p != ' ' && *p != ')' && *p != '(' && *p != '\n') { if (n < 30) b[n++] = *p; p++; } b[n] = 0; return n; }
static int name(void) { sp(); if (*p != '"') { /* (u bytes) */ char *q = p; if (*p == '(') { while (*p != ')') p++; p++; } else while (*p != ' ' && *p != ')') p++; return str(q, p - q); }
  char *q = ++p; while (*p != '"') { if (*p == '\\') p++; p++; } int r = str(q, p - q); p++; return r; }
static int prem(void) { int b = 0; sp(); p++; for (sp(); *p != ')'; sp()) { if (*p == '=') { p++; b = mx(b, T[num()]); } else { int i = num(); if (i < cF) b = mx(b, F[i]); } } p++; return b; }
static struct { const char *c; int o[4]; int k; } prim[] = {   /* the premises proved, or worked out by hand: offsets of the parameters, a number */
  {"Nat.rec", {2}, 3}, {"List.rec", {2, 3}, 3}, {"Acc.rec", {2, 3}, 3}, {"Eq", {2}, 2}, {"Eq.rec", {2, 2}, 2}, {"Bool.rec", {2}, 2},
  {"List", {3}, 3}, {"List.nil", {3}, 3}, {"List.cons", {3}, 3}, {"Acc", {2}, 2}, {"Quot", {2}, 2}, {"Quot.mk", {2}, 2},
  {"Quot.lift", {2, 2}, 2}, {"Classical.choice", {2}, 2}, {"PEmpty", {2}, 2}, {"PEmpty.rec", {2, 2}, 2},
  {"WType", {3, 3}, 3}, {"WType.mk", {3, 3}, 3}, {"WType.rec", {2, 3, 4}, 4},
  {"Cardinal", {4}, 4}, {0}};   /* the last: what Sem_Stage.card_facts asks for; every use of Cardinal has it, so the rule subStage too */
static int *chunk, nch, cch; static int cb;
static int *Pr, cPr;   /* the bound (+1) of a type or Cardinal in the run before */
static const char *cardFacts[] = {"Cardinal", "Cardinal._quot", "Cardinal.mk._quot", "Setoid.r", "Cardinal.isEquivalent", "Cardinal.isEquivalent._stage2",
  "Cardinal.isEquivalent._symm", "Cardinal.isEquivalent._trans", 0}; static int cardK;
static int through(int t, int top, int now) {
  if (t < 0 || t >= cT || (!top && St[t] == now)) return 0; if (!top) { St[t] = now; if (Own[t]) return F[Own[t] - 1]; }
  int b = 0; if (C1[t]) b = through(C1[t] - 1, 0, now); if (C2[t]) b = mx(b, through(C2[t] - 1, 0, now)); return b;
}
typedef struct { int s, b; } Dec; static Dec *Q; static int nQ, cQ, q0;   /* the round's declarations; q0: where the module's begin */
static struct Mod { char *name, *entry; int from, to; } *Ms; static int nM, cM;
static const char *dir; static int changed; static char entry[256];   /* entry: the module's rule for the levels, or empty */
static void name_out(FILE *f, int s) { fprintf(f, "\"%s\"", S[s]); }
static void file_name(char *fn, const char *mod) { snprintf(fn, 4096, "%s/%s.bnd", dir, mod); }
static void module_end(const char *mod) {
  if (!*mod) return;
  for (int q = q0; q < nQ; q++) { int s = Q[q].s; Q[q].b = E[s].b; if (E[s].b + 1 != (s < cPr ? Pr[s] : 0)) changed++; }
  if (nM == cM) Ms = realloc(Ms, (cM = cM * 2 + 1024) * sizeof *Ms);
  Ms[nM].name = strdup(mod); Ms[nM].entry = strdup(entry); Ms[nM].from = q0; Ms[nM++].to = nQ; q0 = nQ;
}
static void write_all(void) {
  for (int m = 0; m < nM; m++) {
    char fn[4096]; file_name(fn, Ms[m].name); FILE *f = fopen(fn, "wb"); if (!f) { perror(fn); exit(2); }
    fputs(Ms[m].entry, f);
    for (int q = Ms[m].from; q < Ms[m].to; q++) { Vec v = V[Q[q].b]; fputs("(b ", f); name_out(f, Q[q].s); fprintf(f, " %d", v.c);
      for (int j = 0; j < v.n; j++) { fputs(" (", f); name_out(f, v.a[j][0]); fprintf(f, " %d)", v.a[j][1]); } fputs(")\n", f); }
    if (fclose(f)) { perror(fn); exit(2); }
  }
}
/* DIR/bounds.extra, lines A<tab>B: the bound of A covers that of B. For a structure whose typing as a definition uses an equation of a
   later declaration (sc_module.ML, mine) */
static int X[4096][2], nX;
static void read_extra(void) {
  char fn[1024]; static char ln[8192]; snprintf(fn, 1024, "%s/bounds.extra", dir); FILE *f = fopen(fn, "rb"); if (!f) return;
  while (nX < 4096 && fgets(ln, sizeof ln, f)) { ln[strcspn(ln, "\r\n")] = 0; char *t = strchr(ln, '\t'); if (!t) continue; *t = 0; X[nX][0] = str(ln, strlen(ln)); X[nX++][1] = str(t + 1, strlen(t + 1)); }
  fclose(f);
}
/* the bounds of the round before, for the next one; of what changed, up to six are named if tell */
static void next_round(int tell) {
  for (int q = 0; q < nQ; q++) {
    int s = Q[q].s, b = Q[q].b, m = V[b].c; GROW(Pr, cPr, s);
    if (tell && Pr[s] != b + 1 && tell++ < 8) fprintf(stderr, "  still changing: %s\n", S[s]);
    Pr[s] = b + 1; for (int j = 0; j < V[b].n; j++) if (V[b].a[j][1] > m) m = V[b].a[j][1];
    for (int i = 0; cardFacts[i]; i++) if (!strcmp(cardFacts[i], S[s]) && m > cardK) cardK = m;
  }
  for (int i = 0; i < cE; i++) { if (E[i].def) { free(E[i].fs); free(E[i].ps); } memset(&E[i], 0, sizeof *E); }
  for (int m = 0; m < nM; m++) { free(Ms[m].name); free(Ms[m].entry); } nM = nQ = q0 = 0; changed = 0;
}
/* the derivations' records: a module's start (M name), a text record (levels, declarations), a term or a fact by its tag */
static unsigned char *B; static size_t N, P, capB; static FILE *lst; static int nt, nf; static char *rules[1024];
static unsigned long long rv(void) { unsigned long long x = 0; int s = 0; for (;;) { if (P >= N) { fprintf(stderr, "cut short\n"); exit(2); } unsigned char b = B[P++]; x |= (unsigned long long)(b & 127) << s; if (b < 128) return x; s += 7; } }
static long rz(void) { unsigned long long x = rv(); return x & 1 ? -(long)(x >> 1) : (long)(x >> 1); }
static int bstr(void) { int n = rv(); char *q = (char *)B + P; P += n; int e = 0; for (int i = 0; i < n; i++) e += q[i] == '"' || q[i] == '\\';
  if (!e) return str(q, n); char *t = malloc(n + e + 1); int m = 0; for (int i = 0; i < n; i++) { if (q[i] == '"' || q[i] == '\\') t[m++] = '\\'; t[m++] = q[i]; } int r = str(t, m); free(t); return r; }
/* 0: the end; 'x': a line in ln; else the record's tag, P after it */
static int next(char *ln, size_t cap) {
  for (;;) {
    if (P >= N) {
      if (!lst) { char fn[2048]; snprintf(fn, 2048, "%s/bounds.lst", dir); lst = fopen(fn, "rb"); if (!lst) { perror(fn); exit(2); } }
      char m[2048], fn[4096]; do { if (!fgets(m, 2048, lst)) return 0; m[strcspn(m, "\r\n")] = 0; } while (!*m);
      snprintf(fn, 4096, "%s/%s.deriv", dir, m); FILE *f = fopen(fn, "rb"); if (!f) { perror(fn); exit(2); }
      _fseeki64(f, 0, SEEK_END); N = _ftelli64(f); _fseeki64(f, 0, SEEK_SET); if (N > capB) { free(B); B = malloc(capB = N + N / 2); }
      if (fread(B, 1, N, f) != N || N < 6 || memcmp(B, "\xFFMLCB3", 6)) { fprintf(stderr, "not read, or not MLCB3: %s\n", fn); exit(2); } fclose(f); P = 0; nt = nf = 0;
      snprintf(ln, cap, "M %s\n", m); return 'x';
    }
    int t = B[P++];
    if (t == 0xFF) P += 5;
    else if (t == 1) { int c = rv(), n = rv(); if (c >= 1024) { fprintf(stderr, "a rule numbered %d\n", c); exit(2); } free(rules[c]); rules[c] = malloc(n + 1); memcpy(rules[c], B + P, n); rules[c][n] = 0; P += n; }
    else if (t == 2) { size_t n = rv(); if (n + 2 > cap) { fprintf(stderr, "a line too long\n"); exit(2); } memcpy(ln, B + P, n); ln[n] = '\n'; ln[n + 1] = 0; P += n; return 'x'; }
    else if (t == 0x20 || t == 0x21) rv();
    else if ((t >= 16 && t <= 25) || t == 0x30 || t == 0x31) return t;
    else { fprintf(stderr, "unknown record %d\n", t); exit(2); }
  }
}
/* once through all derivations; last: what it found is told */
static int cap_line = 1 << 26; static char *ln;
static long go_through(int last) {
  size_t cap = cap_line; long miss = 0, nd = 0, foreign = 0; char mod[512] = "";
  static int maxT, maxF;   /* cleared at the next module, that of the next round too */
  long hist[64] = {0}; int maxN = 0, topN = 0, maxAll = 0, top = 0;
  for (;;) {
    int tag = next(ln, cap), ok = tag != 0;
    if (!ok || (tag == 'x' && ln[0] == 'M')) {
      if (nch) { fprintf(stderr, "facts after the last declaration of %s: of one that failed\n", mod); }
      module_end(mod); nch = 0; cb = 0; if (!ok) break;
      if (cT) { size_t z = (maxT + 1) * 4L; memset(T, 0, z); memset(U, 0, z); memset(R, 0, z); memset(D, 0, z); memset(Own, 0, z); memset(St, 0, z); memset(C1, 0, z); memset(C2, 0, z); } if (cF) memset(F, 0, (maxF + 1) * 4L); maxT = maxF = 0;
      strncpy(mod, ln + 2, 511); mod[strcspn(mod, "\r\n")] = 0; *entry = 0; continue;
    }
    if (tag == 'x' && !strncmp(ln, "(m ", 3)) { snprintf(entry, sizeof entry, "%.*s\n", (int)strcspn(ln, "\r\n"), ln); continue; }
    if (tag == 'x' && ln[0] != '(') continue;
    char c = tag != 'x' ? 0 : ln[1], w[32]; p = ln + 2;
    if (c == 'l') { int i = num(); GROW(L, cL, i); word(w);
      if (*w == 'z') L[i].k = 'z'; else if (*w == 's') { L[i].k = 's'; L[i].a = num(); } else if (*w == 'p') { L[i].k = 'p'; L[i].a = name(); }
      else { L[i].k = 'm'; L[i].a = num(); L[i].b = num(); } }
    else if (tag >= 16 && tag <= 25) { int i = ++nt, b = 0, u = -1, r = -1;
      if (i >= cT) { int o = cT; cT = i * 2 + 1024; int **A[8] = { &T, &U, &R, &D, &Own, &St, &C1, &C2 }; for (int q = 0; q < 8; q++) { *A[q] = realloc(*A[q], cT * 4L); memset(*A[q] + o, 0, (cT - o) * 4L); } }
      if (i > maxT) maxT = i;
      if (tag == 16) { int l = rv(); b = u = flat(l, 2); r = flat(l, 1); }
      else if (tag == 17) { int s = bstr(), us[4096], n = rv(); if (n > 4096) { fprintf(stderr, "%s in %s: more than 4096 levels\n", S[s], mod); exit(2); } for (int k = 0; k < n; k++) us[k] = rv();
        if (s >= cE || !E[s].def) { miss++; if (last && miss < 20) fprintf(stderr, "no entry: %s in %s\n", S[s], mod); }
        else for (int e = 0; e < 2; e++) { Vec v = V[e ? E[s].r : E[s].b]; int x = mk(v.c, 0, NULL);
          for (int j = 0; j < v.n; j++) { int q; for (q = 0; q < E[s].np && E[s].ps[q] != v.a[j][0]; q++);
            if (q < n) x = mx(x, flat(us[q], v.a[j][1])); else x = mx(x, mk(v.a[j][1], 0, NULL)); }   /* not a parameter of it: 0 there (SC_Fact.linst) */
          if (e) u = x; else b = x; } }
      else if (tag == 24) { int n = rv(); P += n; }
      else if (tag == 25) { int n = rv(); P += n; rz(); int e = i - rv(); b = T[e]; C1[i] = e + 1; }
      else if (tag <= 19) { rz(); int ty = i - rv(); D[i] = ty; C1[i] = ty + 1; b = T[ty]; u = R[ty]; if (tag == 19) { int e = i - rv(); b = mx(b, T[e]); C2[i] = e + 1; } }
      else { int v = i - rv(), x = i - rv(); b = mx(T[v], T[x]); C1[i] = v + 1; C2[i] = x + 1;
        if (tag == 20) u = U[v];
        else if (tag == 22) { u = mx(add(U[D[v]], 1), U[x]); b = mx(b, u); r = R[x]; }
        else { u = U[x]; r = R[x]; } }
      T[i] = b; U[i] = u < 0 ? b : u; R[i] = r < 0 ? b : r; }
    else if (tag == 0x30 || tag == 0x31) { int i = ++nf; GROW(F, cF, i); if (i > maxF) maxF = i; const char *w = rules[rv()]; int l = rv(), r = l + rz();
      int b = mx(T[l], T[r]), n = rv(); while (n--) { int d = rv(); b = mx(b, d ? F[i - d] : T[l + rz()]); }
      n = rv(); while (n--) { int t = l + rz(); if (t >= 0 && t < cT) b = mx(b, T[t]); } n = rv(); while (n--) rz();
      if (tag == 0x31) { int inf = !strncmp(w, "infer", 5); if (inf || !strcmp(w, "lam") || !strcmp(w, "zlam")) b = mx(b, through(l, 1, nd + 1));
        if (!inf && strcmp(w, "conv") && strcmp(w, "tyconv") && !Own[l]) Own[l] = i + 1; }
      F[i] = b; cb = mx(cb, b); if (nch >= cch) chunk = realloc(chunk, (cch = cch * 2 + 1024) * 4L); chunk[nch++] = i; }
    else if (c == 'd') { int s = name(); word(w); int ps[256], n = 0; sp(); p++; for (sp(); *p != ')'; sp()) ps[n++] = name(); p++;
      int b = 0, ty = -1; for (sp(); *p >= '0' && *p <= '9'; sp()) { int x = num(); if (ty < 0) ty = x; b = mx(b, T[x]); } if (*p == '(') b = mx(b, prem());
      for (int k = 0; prim[k].c; k++) if (!strcmp(prim[k].c, S[s])) for (int j = 0; j < n && j < 4; j++) { int a[1][2] = {{ ps[j], prim[k].o[j] }}; b = mx(b, mk(prim[k].k, 1, a)); }
      if (s < cPr && Pr[s]) b = mx(b, Pr[s] - 1);
      for (int k = 0; k < nX; k++) if (X[k][0] == s && X[k][1] < cPr && Pr[X[k][1]]) b = mx(b, Pr[X[k][1]] - 1);
      if (cardK && !strcmp(S[s], "Cardinal") && n == 1) { int a[1][2] = {{ ps[0], cardK }}; b = mx(b, mk(cardK, 1, a)); }
      b = mx(b, cb); for (int q = 0; q < nch; q++) F[chunk[q]] = b;
      int isind = !strcmp(w, "ind");
      /* a structure as a sum of its fields: their types are in the constructor's */
      if (!strcmp(w, "ctor")) {   /* and those facts: others rest on them. The constructor is not always the next one */
        int k = strlen(S[s]); while (k && S[s][k - 1] != '.') k--; int d = k > 1 ? str(S[s], k - 1) : -1;
        if (d >= 0 && d < cE && E[d].def) { E[d].b = mx(E[d].b, b); for (int q = 0; q < E[d].nfs; q++) F[E[d].fs[q]] = E[d].b; } }      GROW(E, cE, s); E[s].def = 1; E[s].np = n; E[s].b = b; E[s].r = R[ty]; if (isind) { E[s].nfs = nch; E[s].fs = memcpy(malloc(nch * 4 + 4), chunk, nch * 4); } E[s].ps = memcpy(malloc(n * 4 + 4), ps, n * 4); nd++; nch = 0; cb = 0;
      if (nQ >= cQ) Q = realloc(Q, (cQ = cQ * 2 + 1024) * sizeof *Q); Q[nQ++].s = s;
      Vec v = V[b]; int m = v.c, fo = 0; for (int j = 0; j < v.n; j++) { if (v.a[j][1] > m) m = v.a[j][1]; int q; for (q = 0; q < n && ps[q] != v.a[j][0]; q++); fo += q == n; }
      foreign += !!fo; if (v.n > maxN) { maxN = v.n; topN = s; } hist[m < 63 ? m : 63]++; if (m > maxAll) { maxAll = m; top = s; }
    }
  }
  if (lst) { fclose(lst); lst = NULL; } P = N = 0;
  if (!last) return miss;
  printf("declarations %ld, with parameters not their own in the bound %ld, highest offset %d (%s)\n", nd, foreign, maxAll, nd ? S[top] : "none");
  printf("most parameters in a bound %d (%s)\n", maxN, nd ? S[topN] : "none");
  for (int i = 0; i < 64; i++) if (hist[i]) printf("highest offset %d: %ld declarations\n", i, hist[i]);
  return miss;
}
int main(int argc, char **argv) {
  if (argc != 2) { fprintf(stderr, "usage: bounds DIR\n"); return 2; } dir = argv[1];
  int most = getenv("ROUNDS") ? atoi(getenv("ROUNDS")) : 40;
  HT = calloc(hN, 4); SH = calloc(sN, 4); ln = malloc(cap_line); mk(0, 0, NULL); read_extra();
  for (int r = 1; ; r++) {
    long miss = go_through(0);
    if (r == 1) for (int m = 0; m < nM; m++) { char fn[4096]; file_name(fn, Ms[m].name); remove(fn); }   /* none of another run stays */
    if (miss) { next_round(0); go_through(1); fprintf(stderr, "bounds: %ld uses of constants that no declaration before them is of: no file is written\n", miss); return 2; }
    if (!changed) { printf("settled after %d rounds\n", r); break; }
    if (r >= most) { int n = changed; next_round(1); fprintf(stderr, "bounds: not settled after %d rounds, %d declarations still change: no file is written\n", r, n); return 2; }
    next_round(0);
  }
  write_all(); next_round(0); go_through(1);
  return 0;
}
