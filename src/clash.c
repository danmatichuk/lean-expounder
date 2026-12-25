/* clash: bound variables whose number is that of another variable near them, in expounder's ordered binary derivations
   (MLCB3, format.c), read without Isabelle.

     clash LIST        LIST: one derivation path a line; a line for each module with a clash, the total at the end

   The kernel replay (Semantic/sem_cert.ML) names a variable by its number and discharges x \<in> A when it closes a binder x : A.
   It cannot if
     own:     A, as the replay shows it, names another variable of x's number;
     context: another variable free in the body has such a variable in its type (or in the type of one named there).
   Counted apart by the number: 'term' (not negative: from the export, or made from the numbers of a term), 'fresh' (freshId), 'renamed' (renameId; the
   replay names those apart in the case 'own'). As the replay shows terms: a marked proof is 0, a let's variable its value. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <stdbool.h>
typedef uint32_t u32; typedef uint64_t u64;
#define RENAME_TOP (INT32_MIN + (1 << 30))
static unsigned char *B; static size_t N;
static void *xr(void *p, size_t n) { p = realloc(p, n ? n : 1); if (!p) { fprintf(stderr, "out of memory (%zu)\n", n); exit(1); } return p; }
static u64 rv(size_t *p) { u64 x = 0; int s = 0; for (;;) { unsigned char b = B[(*p)++]; x |= (u64)(b & 127) << s; if (b < 128) return x; s += 7; } }
static int64_t rz(size_t *p) { u64 x = rv(p); return (x & 1) ? -(int64_t)(x >> 1) : (int64_t)(x >> 1); }
enum { SORT, CONST, VAR, VARV, APP, LAM, PI, LET, LIT, PROJ };
static unsigned char *tk, *tproof; static u32 *ta, *tb, *S, *C; static int64_t *vid; static size_t nt, capt;
static void need_t(void) {
  if (nt + 2 < capt) return;
  capt = capt ? capt * 2 : 1 << 20;
  tk = xr(tk, capt); tproof = xr(tproof, capt); vid = xr(vid, 8 * capt); ta = xr(ta, 4 * capt); tb = xr(tb, 4 * capt); S = xr(S, 4 * capt); C = xr(C, 4 * capt);
}
/* sets of numbers, each once: 0 is the empty one. S: the variable nodes shown free in a term; C: for a variable, the numbers in its type and in theirs */
static int64_t *el; static size_t nel, cel; static u64 *at; static u32 *len, ns; static size_t cs; static u32 *ht; static size_t nh;
static u64 hs(const int64_t *a, u32 n) { u64 h = n; for (u32 k = 0; k < n; k++) { h = (h ^ (u64)a[k]) * 0x9E3779B97F4A7C15ull; h ^= h >> 29; } return h; }
static void sets_start(void) { if (!nh) { nh = 1 << 20; ht = xr(ht, 4 * nh); cs = 1 << 16; at = xr(at, 8 * cs); len = xr(len, 4 * cs); } memset(ht, 0, 4 * nh); nel = 0; ns = 1; at[0] = 0; len[0] = 0; }
static u32 mk(const int64_t *a, u32 n) {
  if (!n) return 0;
  if (2 * (size_t)ns > nh) { nh *= 2; ht = xr(ht, 4 * nh); memset(ht, 0, 4 * nh); for (u32 s = 1; s < ns; s++) { u64 h = hs(el + at[s], len[s]) & (nh - 1); while (ht[h]) h = (h + 1) & (nh - 1); ht[h] = s; } }
  u64 h = hs(a, n) & (nh - 1);
  for (; ht[h]; h = (h + 1) & (nh - 1)) { u32 s = ht[h]; if (len[s] == n && !memcmp(el + at[s], a, 8 * n)) return s; }
  if (ns == cs) { cs *= 2; at = xr(at, 8 * cs); len = xr(len, 4 * cs); }
  if (nel + n > cel) { cel = 2 * cel + n; el = xr(el, 8 * cel); }
  memcpy(el + nel, a, 8 * n); at[ns] = nel; len[ns] = n; nel += n; ht[h] = ns; return ns++;
}
static int64_t *tmp; static size_t ctmp;
static u32 uni(u32 a, u32 b) {
  if (a == b || !b) return a; if (!a) return b;
  u32 n = len[a], m = len[b], i = 0, j = 0, k = 0; if (n + m > ctmp) { ctmp = 2 * (n + m); tmp = xr(tmp, 8 * ctmp); }
  const int64_t *x = el + at[a], *y = el + at[b];
  while (i < n || j < m) { if (j == m || (i < n && x[i] < y[j])) tmp[k++] = x[i++]; else { if (i < n && x[i] == y[j]) i++; tmp[k++] = y[j++]; } }
  return k == n ? a : k == m ? b : mk(tmp, k);
}
static u32 one(int64_t x) { return mk(&x, 1); }
static bool mem(int64_t x, u32 s) { const int64_t *a = el + at[s]; u32 l = 0, r = len[s]; while (l < r) { u32 m = (l + r) / 2; if (a[m] < x) l = m + 1; else r = m; } return l < len[s] && a[l] == x; }
/* the variable nodes of s without those of number i */
static u32 without(u32 s, int64_t i) {
  u32 k = 0, n = len[s]; if (n > ctmp) { ctmp = 2 * n; tmp = xr(tmp, 8 * ctmp); }
  for (u32 j = 0; j < n; j++) { int64_t w = el[at[s] + j]; if (vid[w] != i) tmp[k++] = w; }
  return k == n ? s : mk(tmp, k);
}
static u32 closure(u32 s) { u32 c = 0, n = len[s]; for (u32 j = 0; j < n; j++) { u32 w = (u32)el[at[s] + j]; c = uni(c, one(vid[w])); c = uni(c, C[w]); } return c; }

int main(int argc, char **argv) {
  if (argc != 2) { fprintf(stderr, "clash LIST\n"); return 2; }
  FILE *lst = fopen(argv[1], "rb"); if (!lst) { perror(argv[1]); return 1; }
  char path[4096]; u64 all[2][3] = {{0}}, binders = 0; int mods = 0, with = 0, bad = 0; const char *cls[3] = {"term", "fresh", "renamed"};
  while (fgets(path, sizeof path, lst)) {
    path[strcspn(path, "\r\n")] = 0; if (!path[0]) continue;
    FILE *f = fopen(path, "rb"); if (!f) { perror(path); bad++; continue; }
    fseeko(f, 0, SEEK_END); N = ftello(f); fseeko(f, 0, SEEK_SET); B = xr(B, N + 16); size_t got = fread(B, 1, N, f); fclose(f);
    if (got != N || N < 6 || memcmp(B, "\xFFMLCB3", 6)) { fprintf(stderr, "not read, or not MLCB3: %s\n", path); bad++; continue; }
    mods++; nt = 0; size_t p = 0; char ex[2][3][96]; memset(ex, 0, sizeof ex); u64 cnt[2][3] = {{0}};
    while (p < N) {
      unsigned char t = B[p++]; u64 n;
      if (t == 0xFF) p += 5;
      else if (t == 1) { rv(&p); n = rv(&p); p += n; }
      else if (t == 2) { n = rv(&p); p += n; }
      else if (t == 0x20) { u64 d = rv(&p); tproof[nt - d] = 1; }
      else if (t == 0x21) rv(&p);
      else if (t >= 16 && t <= 25) {
        need_t(); u32 i = ++nt; tk[i] = t - 16; tproof[i] = 0; ta[i] = tb[i] = 0; vid[i] = 0;
        switch (t - 16) {
          case SORT: rv(&p); break;
          case CONST: { n = rv(&p); p += n; u64 m = rv(&p); while (m--) rv(&p); break; }
          case VAR: vid[i] = rz(&p); ta[i] = i - rv(&p); break;
          case VARV: vid[i] = rz(&p); ta[i] = i - rv(&p); tb[i] = i - rv(&p); break;
          case APP: case LAM: case PI: case LET: ta[i] = i - rv(&p); tb[i] = i - rv(&p); break;
          case LIT: n = rv(&p); p += n; break;
          case PROJ: n = rv(&p); p += n; tb[i] = (u32)rz(&p); ta[i] = i - rv(&p); break;
        }
      }
      else if (t == 0x30 || t == 0x31) {
        rv(&p); rv(&p); rz(&p); n = rv(&p); while (n--) if (!rv(&p)) rz(&p);
        n = rv(&p); while (n--) rz(&p); n = rv(&p); while (n--) rz(&p);
      }
      else { fprintf(stderr, "%s: unknown record %d at %zu\n", path, t, p - 1); bad++; break; }
    }
    sets_start();
    for (u32 t = 1; t <= nt; t++) {
      u32 s = 0; C[t] = 0;
      if (tk[t] == VAR) C[t] = closure(S[ta[t]]);
      if (!tproof[t]) switch (tk[t]) {
        case VAR: s = one(t); break;
        case VARV: s = S[tb[t]]; break;
        case APP: s = uni(S[ta[t]], S[tb[t]]); break;
        case LET: s = uni(S[ta[t]], S[tb[t]]); break;
        case PROJ: s = S[ta[t]]; break;
        case LAM: case PI: {
          u32 v = ta[t], b = S[tb[t]]; int64_t i = vid[v]; if (tk[v] != VAR) { s = uni(S[v], b); break; }
          int c = i >= 0 ? 0 : i > RENAME_TOP ? 1 : 2; binders++; s = without(b, i);
          for (int w = 0; w < 2; w++) {
            u32 k = 0, hit = 0;
            if (w == 0) hit = mem(i, C[v]) ? v : 0; else for (; k < len[s] && !hit; k++) if (mem(i, C[el[at[s] + k]])) hit = (u32)el[at[s] + k];
            if (hit && !cnt[w][c]++) snprintf(ex[w][c], sizeof ex[w][c], "binder %u, variable %lld%s", t, (long long)i, w ? "" : " in its own type");
          }
          s = uni(S[ta[v]], s); break; }
      }
      S[t] = s;
    }
    const char *b = strrchr(path, '/'); b = b ? b + 1 : path; bool any = false;
    for (int w = 0; w < 2; w++) for (int c = 0; c < 3; c++) if (cnt[w][c]) { all[w][c] += cnt[w][c]; any = true; printf("%s\t%s\t%s\t%llu\t%s\n", b, w ? "context" : "own", cls[c], (unsigned long long)cnt[w][c], ex[w][c]); }
    with += any;
  }
  printf("%d modules, %d not read, %llu binders; %d modules with a clash; own: term %llu, fresh %llu, renamed %llu; context: term %llu, fresh %llu, renamed %llu\n", mods, bad, (unsigned long long)binders, with,
    (unsigned long long)all[0][0], (unsigned long long)all[0][1], (unsigned long long)all[0][2], (unsigned long long)all[1][0], (unsigned long long)all[1][1], (unsigned long long)all[1][2]);
  return bad ? 1 : 0;
}
