/* Utilities: exceptions, arenas, hash maps, names, time (util.sml, config.sml). */
#include "mlc.h"
#include <stdarg.h>
#include <time.h>

/* ---------------- exceptions ---------------- */
Handler *g_handler = NULL;
int g_ex = 0;
char *g_exmsg = NULL;
int g_exconst = 0;

void try_push(Handler *h) { h->smark = smark(); h->prev = g_handler; g_handler = h; }
void try_pop(Handler *h) { g_handler = h->prev; }

_Noreturn void throw_ex(int kind) {
  Handler *h = g_handler;
  g_ex = kind;
  if (!h) {
    fprintf(stdout, "uncaught exception: %s\n", kind == EX_FAIL ? (g_exmsg ? g_exmsg : "Fail") : "exception");
    fflush(stdout);
    exit(0);
  }
  g_handler = h->prev;
  srelease(h->smark);
  __builtin_longjmp(h->jb, 1);
}
_Noreturn void rethrow(void) { throw_ex(g_ex); }
static void setmsg(const char *m) { free(g_exmsg); g_exmsg = xstrdup(m); }
_Noreturn void err(const char *msg) { setmsg(msg); throw_ex(EX_TYPE); }
_Noreturn void errf(const char *fmt, ...) {
  char buf[4096]; va_list ap; va_start(ap, fmt); vsnprintf(buf, sizeof buf, fmt, ap); va_end(ap);
  err(buf);
}
_Noreturn void raise_unknown(int c) { g_exconst = c; throw_ex(EX_UNKNOWN); }
_Noreturn void raise_timeout(void) { throw_ex(EX_TIMEOUT); }
_Noreturn void raise_subscript(void) { throw_ex(EX_SUBSCRIPT); }
_Noreturn void raise_fail(const char *msg) { setmsg(msg); throw_ex(EX_FAIL); }
_Noreturn void fatal(const char *fmt, ...) {
  va_list ap; va_start(ap, fmt); fprintf(stdout, "fatal: "); vfprintf(stdout, fmt, ap); va_end(ap);
  fprintf(stdout, "\n"); fflush(stdout); exit(3);
}

/* ---------------- memory ---------------- */
size_t g_palloc_bytes = 0;
#ifndef MEMSITES
void *xmalloc(size_t n) { void *p = malloc(n ? n : 1); if (!p) fatal("out of memory (%zu bytes)", n); return p; }
void *xcalloc(size_t n, size_t m) { void *p = calloc(n ? n : 1, m ? m : 1); if (!p) fatal("out of memory"); return p; }
void *xrealloc(void *p, size_t n) { p = realloc(p, n ? n : 1); if (!p) fatal("out of memory (%zu bytes)", n); return p; }
char *xstrdup(const char *s) { size_t n = strlen(s); char *r = xmalloc(n + 1); memcpy(r, s, n + 1); return r; }
#endif

/* permanent bump arena */
static char *p_cur = NULL, *p_end = NULL;
void *palloc(size_t n) {
  n = (n + 15) & ~(size_t)15;
  if ((size_t)(p_end - p_cur) < n) {
    size_t sz = n > (1u << 22) ? n : (1u << 22);
    p_cur = xmalloc(sz); p_end = p_cur + sz;
    g_palloc_bytes += sz;
  }
  void *r = p_cur; p_cur += n; return r;
}

/* scratch: blocks; a mark is (block index << 40) | offset */
typedef struct { char *p; size_t size; } SBlock;
static SBlock *sblocks = NULL;
static size_t snblocks = 0, scapblocks = 0, scur = 0, soff = 0;
size_t g_scratch_bytes = 0;
void *salloc(size_t n) {
  n = (n + 15) & ~(size_t)15;
  if (snblocks == 0 || sblocks[scur].size - soff < n) {
    /* the next block, big enough */
    size_t nb = snblocks == 0 ? 0 : scur + 1;
    if (nb >= snblocks) {
      if (snblocks == scapblocks) { scapblocks = scapblocks ? 2 * scapblocks : 16; sblocks = xrealloc(sblocks, scapblocks * sizeof(SBlock)); }
      size_t sz = n > (16u << 20) ? n : (16u << 20);
      sblocks[snblocks].p = xmalloc(sz); sblocks[snblocks].size = sz; snblocks++;
      g_scratch_bytes += sz;
    } else if (sblocks[nb].size < n) {
      g_scratch_bytes -= sblocks[nb].size;
      free(sblocks[nb].p);
      sblocks[nb].p = xmalloc(n); sblocks[nb].size = n;
      g_scratch_bytes += n;
    }
    scur = nb; soff = 0;
  }
  void *r = sblocks[scur].p + soff; soff += n; return r;
}
size_t smark(void) { return (scur << 40) | soff; }
void srelease(size_t m) { scur = m >> 40; soff = m & (((size_t)1 << 40) - 1); }

/* ---------------- strings ---------------- */
void str_init(Str *b) { b->cap = 64; b->n = 0; b->s = xmalloc(b->cap); b->s[0] = 0; }
void str_addn(Str *b, const char *s, size_t n) {
  if (b->n + n + 1 > b->cap) { while (b->n + n + 1 > b->cap) b->cap *= 2; b->s = xrealloc(b->s, b->cap); }
  memcpy(b->s + b->n, s, n); b->n += n; b->s[b->n] = 0;
}
void str_add(Str *b, const char *s) { str_addn(b, s, strlen(s)); }
void str_addf(Str *b, const char *fmt, ...) {
  char buf[512]; va_list ap; va_start(ap, fmt); int k = vsnprintf(buf, sizeof buf, fmt, ap); va_end(ap);
  if (k < (int)sizeof buf) { str_addn(b, buf, k); return; }
  char *big = xmalloc(k + 1); va_start(ap, fmt); vsnprintf(big, k + 1, fmt, ap); va_end(ap);
  str_addn(b, big, k); free(big);
}
void str_free(Str *b) { free(b->s); b->s = NULL; }

/* ---------------- integer maps ---------------- */
#define EMPTY UINT64_MAX
static void im_alloc(IMap *m, uint32_t cap) {
  m->cap = cap; m->used = 0;
  if (m->scratch) { m->k = salloc(cap * sizeof(uint64_t)); m->v = salloc(cap * sizeof(uint64_t)); }
#ifdef MEMSITES
  else { m->k = ms_malloc(cap * sizeof(uint64_t), m->sf ? m->sf : "imap", m->sl); m->v = ms_malloc(cap * sizeof(uint64_t), m->sf ? m->sf : "imap", m->sl); }
#else
  else { m->k = xmalloc(cap * sizeof(uint64_t)); m->v = xmalloc(cap * sizeof(uint64_t)); }
#endif
  memset(m->k, 0xff, cap * sizeof(uint64_t));
}
void (im_init)(IMap *m, uint32_t cap) { uint32_t c = 16; while (c < cap) c *= 2; m->scratch = false; m->cnt = 0; im_alloc(m, c); }
void im_init_s(IMap *m, uint32_t cap) { uint32_t c = 16; while (c < cap) c *= 2; m->scratch = true; m->cnt = 0; im_alloc(m, c); }
bool im_find(const IMap *m, uint64_t key, uint64_t *val) {
  uint32_t mask = m->cap - 1, i = (uint32_t)mix64(key) & mask;
  for (;;) {
    uint64_t k = m->k[i];
    if (k == key) { if (val) *val = m->v[i]; return true; }
    if (k == EMPTY) return false;
    i = (i + 1) & mask;
  }
}
static void im_grow(IMap *m) {
  uint64_t *ok = m->k, *ov = m->v; uint32_t oc = m->cap;
  im_alloc(m, oc * 2);
  uint32_t mask = m->cap - 1;
  for (uint32_t j = 0; j < oc; j++) if (ok[j] != EMPTY) {
    uint32_t i = (uint32_t)mix64(ok[j]) & mask;
    while (m->k[i] != EMPTY) i = (i + 1) & mask;
    m->k[i] = ok[j]; m->v[i] = ov[j]; m->used++;
  }
  if (!m->scratch) { free(ok); free(ov); }
}
static void im_put(IMap *m, uint64_t key, uint64_t val, bool count_existing) {
  if ((m->used + 1) * 2 > m->cap) im_grow(m);
  uint32_t mask = m->cap - 1, i = (uint32_t)mix64(key) & mask;
  for (;;) {
    uint64_t k = m->k[i];
    if (k == key) { m->v[i] = val; if (count_existing) m->cnt++; return; }
    if (k == EMPTY) { m->k[i] = key; m->v[i] = val; m->used++; m->cnt++; return; }
    i = (i + 1) & mask;
  }
}
void im_insert(IMap *m, uint64_t key, uint64_t val) { im_put(m, key, val, true); }
void im_update(IMap *m, uint64_t key, uint64_t val) { im_put(m, key, val, false); }
void im_clear(IMap *m) {
  if (!m->scratch) { free(m->k); free(m->v); }
  m->cnt = 0; im_alloc(m, 1024);
}
void im_free(IMap *m) { if (!m->scratch) { free(m->k); free(m->v); } m->k = m->v = NULL; }

/* two-word keys */
static void km_alloc(KMap *m, uint32_t cap) {
  m->cap = cap; m->used = 0;
  m->k = xmalloc(2 * (size_t)cap * sizeof(uint64_t)); m->v = xmalloc(cap * sizeof(uint64_t));
  for (uint32_t i = 0; i < cap; i++) m->k[2 * i] = EMPTY;
}
void km_init(KMap *m, uint32_t cap) { uint32_t c = 16; while (c < cap) c *= 2; m->cnt = 0; km_alloc(m, c); }
static inline uint32_t khash(uint64_t a, uint64_t b) { return (uint32_t)mix64(a * 0x9E3779B97F4A7C15ULL ^ mix64(b)); }
bool km_find(const KMap *m, uint64_t k1, uint64_t k2, uint64_t *val) {
  uint32_t mask = m->cap - 1, i = khash(k1, k2) & mask;
  for (;;) {
    uint64_t a = m->k[2 * i];
    if (a == EMPTY) return false;
    if (a == k1 && m->k[2 * i + 1] == k2) { if (val) *val = m->v[i]; return true; }
    i = (i + 1) & mask;
  }
}
void km_insert(KMap *m, uint64_t k1, uint64_t k2, uint64_t val) {
  if ((m->used + 1) * 2 > m->cap) {
    uint64_t *ok = m->k, *ov = m->v; uint32_t oc = m->cap;
    km_alloc(m, oc * 2);
    uint32_t mask = m->cap - 1;
    for (uint32_t j = 0; j < oc; j++) if (ok[2 * j] != EMPTY) {
      uint32_t i = khash(ok[2 * j], ok[2 * j + 1]) & mask;
      while (m->k[2 * i] != EMPTY) i = (i + 1) & mask;
      m->k[2 * i] = ok[2 * j]; m->k[2 * i + 1] = ok[2 * j + 1]; m->v[i] = ov[j]; m->used++;
    }
    free(ok); free(ov);
  }
  uint32_t mask = m->cap - 1, i = khash(k1, k2) & mask;
  for (;;) {
    uint64_t a = m->k[2 * i];
    if (a == EMPTY) { m->k[2 * i] = k1; m->k[2 * i + 1] = k2; m->v[i] = val; m->used++; m->cnt++; return; }
    if (a == k1 && m->k[2 * i + 1] == k2) { m->v[i] = val; m->cnt++; return; }
    i = (i + 1) & mask;
  }
}
void km_clear(KMap *m) { free(m->k); free(m->v); m->cnt = 0; km_alloc(m, 1024); }

/* ---------------- names ---------------- */
static char **names = NULL;
static int nnames = 0, capnames = 0;
static int *ntab = NULL; static uint32_t ncap = 0;
static uint32_t shash(const char *s, size_t n) {
  uint64_t h = 1469598103934665603ULL;
  for (size_t i = 0; i < n; i++) { h ^= (unsigned char)s[i]; h *= 1099511628211ULL; }
  return (uint32_t)mix64(h);
}
int name_intern_n(const char *s, size_t n) {
  if (!ntab || (uint32_t)(nnames + 1) * 2 > ncap) {
    uint32_t oc = ncap; int *ot = ntab;
    ncap = ncap ? ncap * 2 : 8192; ntab = xmalloc(ncap * sizeof(int));
    for (uint32_t i = 0; i < ncap; i++) ntab[i] = -1;
    for (uint32_t j = 0; j < oc; j++) if (ot[j] >= 0) {
      const char *q = names[ot[j]]; uint32_t i = shash(q, strlen(q)) & (ncap - 1);
      while (ntab[i] >= 0) i = (i + 1) & (ncap - 1);
      ntab[i] = ot[j];
    }
    free(ot);
  }
  uint32_t i = shash(s, n) & (ncap - 1);
  for (;;) {
    int k = ntab[i];
    if (k < 0) break;
    if (strlen(names[k]) == n && memcmp(names[k], s, n) == 0) return k;
    i = (i + 1) & (ncap - 1);
  }
  if (nnames == capnames) { capnames = capnames ? 2 * capnames : 8192; names = xrealloc(names, capnames * sizeof(char *)); }
  char *c = palloc(n + 1); memcpy(c, s, n); c[n] = 0;
  names[nnames] = c; ntab[i] = nnames;
  return nnames++;
}
int name_intern(const char *s) { return name_intern_n(s, strlen(s)); }
const char *name_str(int i) { return names[i]; }

/* ---------------- config, time ---------------- */
Config cfg;
bool g_has_deadline = false;
double g_deadline = 0;
uint64_t g_ticks = 0;
char *g_stack_base = NULL;
size_t term_bytes(void);
extern size_t g_scratch_bytes;
double now_sec(void) { struct timespec ts; timespec_get(&ts, TIME_UTC); return ts.tv_sec + ts.tv_nsec * 1e-9; }
void tick_check(void) {
  if (!g_has_deadline) return;
  if (now_sec() > g_deadline) raise_timeout();
  if (cfg.declNodes > cfg.nodeLimit) { cfg.nodeStops++; raise_timeout(); }
  if (term_bytes() + g_palloc_bytes + g_scratch_bytes > cfg.heapLimit) {
    cfg.heapStops++;
    printf("    [heap limit] declaration stopped\n");
    raise_timeout();
  }
}
