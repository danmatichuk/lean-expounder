/* -DMEMSITES: live malloc bytes by allocation site (diagnosis of what a long run keeps) */
#include <stdlib.h>
#include <string.h>
#include <stdio.h>
#include <stdint.h>
typedef struct { size_t size; uint32_t site; uint32_t magic; } Hdr;
#define NSITE 1024
static struct { const char *f; int l; size_t live; size_t n; } sites[NSITE];
static int nsites = 0;
static uint32_t site(const char *f, int l) {
  for (int i = 0; i < nsites; i++) if (sites[i].l == l && sites[i].f == f) return i;
  if (nsites == NSITE) return NSITE - 1;
  sites[nsites].f = f; sites[nsites].l = l; return nsites++;
}
void ms_dump(void);
static size_t total = 0, nextReport = (size_t)6 << 30;
static void grew(size_t n) { total += n; if (total > nextReport) { nextReport = total + ((size_t)2 << 30); printf("[grown] "); ms_dump(); fflush(stdout); } }
void *ms_malloc(size_t n, const char *f, int l) {
  Hdr *h = malloc(sizeof(Hdr) + (n ? n : 1));
  if (!h) { fprintf(stderr, "out of memory (%zu bytes) at %s:%d\n", n, f, l); exit(3); }
  h->size = n; h->site = site(f, l); h->magic = 0x5eed5eed; sites[h->site].live += n; sites[h->site].n++;
  grew(n);
  return h + 1;
}
void *ms_calloc(size_t n, size_t m, const char *f, int l) { void *p = ms_malloc(n * m, f, l); memset(p, 0, n * m); return p; }
void ms_free(void *p) {
  if (!p) return;
  Hdr *h = (Hdr *)p - 1;
  if (h->magic != 0x5eed5eed) { fprintf(stderr, "ms_free: not ours\n"); abort(); }
  sites[h->site].live -= h->size; total -= h->size; sites[h->site].n--; h->magic = 0; free(h);
}
void *ms_realloc(void *p, size_t n, const char *f, int l) {
  if (!p) return ms_malloc(n, f, l);
  Hdr *h = (Hdr *)p - 1;
  if (h->magic != 0x5eed5eed) { fprintf(stderr, "ms_realloc: not ours\n"); abort(); }
  sites[h->site].live -= h->size; total -= h->size; sites[h->site].n--;
  h = realloc(h, sizeof(Hdr) + (n ? n : 1));
  if (!h) { fprintf(stderr, "out of memory (%zu bytes) at %s:%d\n", n, f, l); exit(3); }
  h->size = n; h->site = site(f, l); sites[h->site].live += n; sites[h->site].n++;
  grew(n);
  return h + 1;
}
char *ms_strdup(const char *s, const char *f, int l) { size_t n = strlen(s) + 1; char *r = ms_malloc(n, f, l); memcpy(r, s, n); return r; }
void ms_dump(void) {
  size_t tot = 0; int idx[NSITE];
  for (int i = 0; i < nsites; i++) { tot += sites[i].live; idx[i] = i; }
  for (int i = 0; i < nsites; i++) for (int j = i + 1; j < nsites; j++) if (sites[idx[j]].live > sites[idx[i]].live) { int t = idx[i]; idx[i] = idx[j]; idx[j] = t; }
  printf("[sites] live %.0f MB:", tot / 1048576.0);
  for (int i = 0; i < nsites && i < 14; i++) printf(" %s:%d %.0f MB (%zu);", sites[idx[i]].f, sites[idx[i]].l, sites[idx[i]].live / 1048576.0, sites[idx[i]].n);
  printf("\n");
}
