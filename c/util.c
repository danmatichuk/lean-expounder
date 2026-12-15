/* Utilities: exceptions, arenas, hash maps, names, time (util.sml, config.sml). */
#include "mlc.h"
#include <stdarg.h>
#include <time.h>

/* ---------------- exceptions ---------------- */
TLS Handler *g_handler = NULL;
TLS int g_ex = 0;
TLS char *g_exmsg = NULL;
TLS int g_exconst = 0;
TLS bool g_worker = false;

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
void *xmalloc(size_t n) { void *p = malloc(n ? n : 1); if (!p) fatal("out of memory (%zu bytes)", n); return p; }
void *xcalloc(size_t n, size_t m) { void *p = calloc(n ? n : 1, m ? m : 1); if (!p) fatal("out of memory"); return p; }
void *xrealloc(void *p, size_t n) { p = realloc(p, n ? n : 1); if (!p) fatal("out of memory (%zu bytes)", n); return p; }
char *xstrdup(const char *s) { size_t n = strlen(s); char *r = xmalloc(n + 1); memcpy(r, s, n + 1); return r; }

/* permanent bump arena */
static TLS char *p_cur = NULL, *p_end = NULL;
void *palloc(size_t n) {
  n = (n + 15) & ~(size_t)15;
  if ((size_t)(p_end - p_cur) < n) {
    size_t sz = n > (1u << 22) ? n : (1u << 22);
    p_cur = xmalloc(sz); p_end = p_cur + sz;
    ATOMIC_ADD(g_palloc_bytes, sz);
  }
  void *r = p_cur; p_cur += n; return r;
}

/* scratch: blocks; a mark is (block index << 40) | offset */
typedef struct { char *p; size_t size; } SBlock;
static TLS SBlock *sblocks = NULL;
static TLS size_t snblocks = 0, scapblocks = 0, scur = 0, soff = 0;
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
      ATOMIC_ADD(g_scratch_bytes, sz);
    } else if (sblocks[nb].size < n) {
      ATOMIC_SUB(g_scratch_bytes, sblocks[nb].size);
      free(sblocks[nb].p);
      sblocks[nb].p = xmalloc(n); sblocks[nb].size = n;
      ATOMIC_ADD(g_scratch_bytes, n);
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
size_t g_map_bytes = 0;
TLS long g_my_bytes = 0;
#define MAP_ADD(n) do { ATOMIC_ADD(g_map_bytes, (n)); g_my_bytes += (long)(n); } while (0)
#define MAP_SUB(n) do { ATOMIC_SUB(g_map_bytes, (n)); g_my_bytes -= (long)(n); } while (0)
#define IM_BYTES(c) (2 * (size_t)(c) * sizeof(uint64_t))
#define KM_BYTES(c) (3 * (size_t)(c) * sizeof(uint64_t))
static void im_alloc(IMap *m, uint32_t cap) {
  m->cap = cap; m->used = 0;
  if (m->scratch) { m->k = salloc(cap * sizeof(uint64_t)); m->v = salloc(cap * sizeof(uint64_t)); }
  else { m->k = xmalloc(cap * sizeof(uint64_t)); m->v = xmalloc(cap * sizeof(uint64_t)); MAP_ADD(IM_BYTES(cap)); }
  memset(m->k, 0xff, cap * sizeof(uint64_t));
}
void im_init(IMap *m, uint32_t cap) { uint32_t c = 16; while (c < cap) c *= 2; m->scratch = false; m->shared = false; m->cnt = 0; im_alloc(m, c); }
void im_share(IMap *m) { m->shared = true; }
bool g_overlap = false;
bool ov_pause(void) { if (!g_overlap || g_worker || !par_active()) return false; par_pause(); return true; }
void ov_resume(bool paused) { if (paused) par_resume(); }
void im_init_s(IMap *m, uint32_t cap) { uint32_t c = 16; while (c < cap) c *= 2; m->scratch = true; m->shared = false; m->cnt = 0; im_alloc(m, c); }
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
  bool pz = m->shared && ov_pause();
  uint64_t *ok = m->k, *ov = m->v; uint32_t oc = m->cap;
  im_alloc(m, oc * 2);
  uint32_t mask = m->cap - 1;
  for (uint32_t j = 0; j < oc; j++) if (ok[j] != EMPTY) {
    uint32_t i = (uint32_t)mix64(ok[j]) & mask;
    while (m->k[i] != EMPTY) i = (i + 1) & mask;
    m->k[i] = ok[j]; m->v[i] = ov[j]; m->used++;
  }
  if (!m->scratch) { free(ok); free(ov); MAP_SUB(IM_BYTES(oc)); }
  ov_resume(pz);
}
static void im_put(IMap *m, uint64_t key, uint64_t val, bool count_existing) {
  if ((m->used + 1) * 2 > m->cap) im_grow(m);
  uint32_t mask = m->cap - 1, i = (uint32_t)mix64(key) & mask;
  for (;;) {
    uint64_t k = m->k[i];
    if (k == key) { m->v[i] = val; if (count_existing) m->cnt++; return; }
    /* the value first: a reader that sees the key sees it */
    if (k == EMPTY) { m->v[i] = val; __atomic_store_n(&m->k[i], key, __ATOMIC_RELEASE); m->used++; m->cnt++; return; }
    i = (i + 1) & mask;
  }
}
void im_insert(IMap *m, uint64_t key, uint64_t val) { im_put(m, key, val, true); }
void im_update(IMap *m, uint64_t key, uint64_t val) { im_put(m, key, val, false); }
void im_clear(IMap *m) {
  bool pz = m->shared && ov_pause();
  if (!m->scratch) { free(m->k); free(m->v); MAP_SUB(IM_BYTES(m->cap)); }
  m->cnt = 0; im_alloc(m, 1024);
  ov_resume(pz);
}
void im_free(IMap *m) {
  bool pz = m->shared && ov_pause();
  if (!m->scratch && m->k) { free(m->k); free(m->v); MAP_SUB(IM_BYTES(m->cap)); } m->k = m->v = NULL;
  ov_resume(pz);
}

/* two-word keys */
static void km_alloc(KMap *m, uint32_t cap) {
  m->cap = cap; m->used = 0;
  m->k = xmalloc(2 * (size_t)cap * sizeof(uint64_t)); m->v = xmalloc(cap * sizeof(uint64_t));
  MAP_ADD(KM_BYTES(cap));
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
    free(ok); free(ov); MAP_SUB(KM_BYTES(oc));
  }
  uint32_t mask = m->cap - 1, i = khash(k1, k2) & mask;
  for (;;) {
    uint64_t a = m->k[2 * i];
    if (a == EMPTY) { m->k[2 * i] = k1; m->k[2 * i + 1] = k2; m->v[i] = val; m->used++; m->cnt++; return; }
    if (a == k1 && m->k[2 * i + 1] == k2) { m->v[i] = val; m->cnt++; return; }
    i = (i + 1) & mask;
  }
}
void km_clear(KMap *m) { free(m->k); free(m->v); MAP_SUB(KM_BYTES(m->cap)); m->cnt = 0; km_alloc(m, 1024); }

/* ---------------- names ---------------- */
static char **names = NULL;
static int nnames = 0, capnames = 0;
static int *ntab = NULL; static uint32_t ncap = 0;
static uint32_t shash(const char *s, size_t n) {
  uint64_t h = 1469598103934665603ULL;
  for (size_t i = 0; i < n; i++) { h ^= (unsigned char)s[i]; h *= 1099511628211ULL; }
  return (uint32_t)mix64(h);
}
/* a worker interns under a lock; the main thread reserves room before the workers start, so
   that name_str, unlocked, never sees the array move */
static volatile int nameLock = 0;
static int name_intern_n0(const char *s, size_t n);
#define NAME_ROOM (1 << 20)
int name_intern_n(const char *s, size_t n) {
  if (!g_worker && g_overlap) {
    /* workers may be interning too: under the lock, and room kept for them (the arrays grown
       only while they are paused) */
    if (capnames - nnames < NAME_ROOM / 2 || (uint32_t)(nnames + NAME_ROOM / 2) * 2 > ncap) {
      bool pz = ov_pause(); name_reserve(NAME_ROOM); ov_resume(pz);
    }
    while (__atomic_exchange_n(&nameLock, 1, __ATOMIC_ACQUIRE)) ;
    int r = name_intern_n0(s, n);
    __atomic_store_n(&nameLock, 0, __ATOMIC_RELEASE);
    return r;
  }
  if (!g_worker) return name_intern_n0(s, n);
  while (__atomic_exchange_n(&nameLock, 1, __ATOMIC_ACQUIRE)) ;
  if (nnames == capnames) fatal("names: no room reserved for the workers");
  int r = name_intern_n0(s, n);
  __atomic_store_n(&nameLock, 0, __ATOMIC_RELEASE);
  return r;
}
void name_reserve(int n) {
  if (capnames - nnames < n) { capnames = nnames + n; names = xrealloc(names, capnames * sizeof(char *)); }
  /* and the table, so that it does not grow while workers look in it */
  while ((uint32_t)(nnames + n) * 2 > ncap) {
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
}
static int name_intern_n0(const char *s, size_t n) {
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
  names[nnames] = c; __atomic_store_n(&ntab[i], nnames, __ATOMIC_RELEASE);
  return nnames++;
}
int name_intern(const char *s) { return name_intern_n(s, strlen(s)); }
const char *name_str(int i) { return names[i]; }

/* ---------------- config, time ---------------- */
TLS Config cfg;
Config *g_mainCfg = NULL;
TLS bool g_has_deadline = false;
TLS double g_deadline = 0;
TLS uint64_t g_ticks = 0;
TLS char *g_stack_base = NULL;
size_t term_bytes(void);
extern size_t g_scratch_bytes;
extern size_t g_cert_bytes;
extern size_t g_map_bytes;
double now_sec(void) { struct timespec ts; timespec_get(&ts, TIME_UTC); return ts.tv_sec + ts.tv_nsec * 1e-9; }
size_t heap_used(void) { return term_bytes() + g_palloc_bytes + g_scratch_bytes + g_cert_bytes + g_map_bytes + g_mbuf_bytes; }
volatile size_t g_wBytes[MAX_WORKERS];
void tick_check(void) {
  if (!g_has_deadline) return;
  if (now_sec() > g_deadline) raise_timeout();
  if (cfg.declNodes > cfg.nodeLimit) { cfg.nodeStops++; raise_timeout(); }
  size_t used = heap_used();
  if (g_worker || g_overlap) {
    /* a worker publishes its own bytes; over the limit only the largest proof stops (the others go
       on), every one past a quarter more. With MLCHECK_OVERLAP the main thread (w 0, not
       published) stops only if it has more than every worker */
    int w = par_worker();
    size_t mine = worker_bytes();
    if (w > 0 && w < MAX_WORKERS) g_wBytes[w] = mine;
    if (used > cfg.heapLimit && used <= cfg.heapLimit + cfg.heapLimit / 4) {
      for (int k = 1; k < MAX_WORKERS; k++) if (k != w && g_wBytes[k] > mine) return;
    }
  }
  if (used > cfg.heapLimit) {
    cfg.heapStops++;
    { size_t mx = 0; for (int k = 1; k < MAX_WORKERS; k++) if (k != par_worker() && g_wBytes[k] > mx) mx = g_wBytes[k];
      printf("    [heap limit] declaration stopped (heap %zu MB; %s %zu MB; largest other proof %zu MB; terms %zu, maps %zu, cert %zu MB)\n",
             used >> 20, g_worker ? "this proof" : "main thread", g_worker ? worker_bytes() >> 20 : 0, mx >> 20,
             term_bytes() >> 20, g_map_bytes >> 20, g_cert_bytes >> 20); }
    raise_timeout();
  }
}
