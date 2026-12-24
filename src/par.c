/* Threads (EXPOUND_THREADS=n): n workers, made at the first use and kept. Jobs come in batches
   (a module's proofs), queued in the order submitted; a worker takes the first job not started
   of the first batch that has one. The main thread calls a batch's done(b, k) for each k in
   order, as soon as jobs 0..k are finished (par_pollBatch, par_waitBatch): with
   EXPOUND_OVERLAP it goes on with the next modules meanwhile, polling between declarations.
   par_run: a batch submitted and waited for, the workers then idle (as before overlap). */
#include "expounder.h"
#include <windows.h>

void worker_init(void);   /* loader.c: a worker's own tables */
void worker_idle(void);   /* loader.c: a worker's own freed when no job is left */

static int nThreads = -1;
int par_threads(void) {
  if (nThreads < 0) { const char *e = getenv("EXPOUND_THREADS"); nThreads = e ? atoi(e) : 0; if (nThreads < 0) nThreads = 0; if (nThreads >= MAX_WORKERS) nThreads = MAX_WORKERS - 1; }
  return nThreads;
}
static TLS int myW = 0;
int par_worker(void) { return myW; }

struct ParBatch {
  int n; ParBatchFn fn; ParDoneFn done; void *ctx; bool alone;
  long id;                 /* distinct for each batch */
  long taken;              /* jobs started, under lk */
  char *doneF;             /* under lk */
  int merged;              /* jobs whose done was called (main thread) */
  struct ParBatch *next;   /* the queue, under lk */
};
static SRWLOCK lk = SRWLOCK_INIT;
static CONDITION_VARIABLE cvWork = CONDITION_VARIABLE_INIT, cvDone = CONDITION_VARIABLE_INIT;
static ParBatch *qHead = NULL, *qTail = NULL;   /* under lk */
static long nextId = 0;
static bool started = false;
static int running = 0;         /* workers in a job, under lk */
static int busy = 0;            /* workers not asleep (in a job or freeing theirs), under lk */
static bool aloneRunning = false, paused = false;
long g_gateWaits = 0;
volatile long g_parDoneCount = 0;   /* jobs finished: the main thread polls when it changes */

/* the first batch with a job not started (under lk) */
static ParBatch *available(void) {
  for (ParBatch *b = qHead; b; b = b->next) if (b->taken < b->n) return b;
  return NULL;
}
static DWORD WINAPI proc(LPVOID arg) {
  myW = (int)(intptr_t)arg; g_worker = true;
  char here; g_stack_base = &here;
  worker_init();
  bool worked = false;
  AcquireSRWLockExclusive(&lk);
  for (;;) {
    ParBatch *b = available();
    /* nothing to do: what it has freed, then asleep */
    if (!b || paused) {
      if (worked) {
        ReleaseSRWLockExclusive(&lk);
        worker_idle();
        worked = false;
        AcquireSRWLockExclusive(&lk);
        continue;
      }
      busy--; WakeAllConditionVariable(&cvDone);
      SleepConditionVariableSRW(&cvWork, &lk, INFINITE, 0);
      busy++;
      continue;
    }
    /* past the heap gate, no proof is started while another runs: the ones running finish (and
       free theirs) first. A batch of jobs alone: each started when none runs, none beside it */
    if (running > 0 && (aloneRunning || b->alone || heap_used() > cfg.heapGate)) {
      if (!aloneRunning && !b->alone) g_gateWaits++;
      SleepConditionVariableSRW(&cvDone, &lk, 50, 0);
      continue;
    }
    long k = b->taken++;
    running++;
    if (b->alone) aloneRunning = true;
    ReleaseSRWLockExclusive(&lk);
    b->fn(b, (int)k);
    worked = true;
    AcquireSRWLockExclusive(&lk);
    running--;
    if (b->alone) aloneRunning = false;
    b->doneF[k] = 1;
    __atomic_add_fetch(&g_parDoneCount, 1, __ATOMIC_RELEASE);
    WakeAllConditionVariable(&cvDone);
    WakeAllConditionVariable(&cvWork);
  }
  return 0;
}
static void start(void) {
  int n = par_threads();
  g_mainCfg = &cfg;
  if (started) return;
  /* a worker's stack: as deep as the main thread's may go (cfg.stackLimit), reserved only */
  SIZE_T reserve = cfg.stackLimit + ((SIZE_T)256 << 20);
  AcquireSRWLockExclusive(&lk); busy = n; ReleaseSRWLockExclusive(&lk);
  for (int w = 1; w <= n; w++) {
    HANDLE h = CreateThread(NULL, reserve, proc, (LPVOID)(intptr_t)w, STACK_SIZE_PARAM_IS_A_RESERVATION, NULL);
    if (!h) fatal("cannot start a worker thread");
    CloseHandle(h);
  }
  started = true;
}

ParBatch *par_submit(int n, ParBatchFn fn, ParDoneFn done, void *ctx, bool alone) {
  start();
  ParBatch *b = xcalloc(1, sizeof *b);
  b->n = n; b->fn = fn; b->done = done; b->ctx = ctx; b->alone = alone; b->id = ++nextId;
  b->doneF = xcalloc(n ? n : 1, 1);
  AcquireSRWLockExclusive(&lk);
  if (qTail) qTail->next = b; else qHead = b;
  qTail = b;
  WakeAllConditionVariable(&cvWork);
  ReleaseSRWLockExclusive(&lk);
  return b;
}
void *par_ctx(ParBatch *b) { return b->ctx; }
long par_batchId(ParBatch *b) { return b->id; }
/* b is the first batch of the queue: every batch before it has been merged and freed */
bool par_isFirst(ParBatch *b) {
  AcquireSRWLockShared(&lk); bool r = qHead == b; ReleaseSRWLockShared(&lk);
  return r;
}
/* done(b, k) for the jobs finished, in order; true once every job is done and merged */
bool par_pollBatch(ParBatch *b) {
  for (;;) {
    if (b->merged == b->n) return true;
    AcquireSRWLockShared(&lk); bool d = b->doneF[b->merged]; ReleaseSRWLockShared(&lk);
    if (!d) return false;
    b->done(b, b->merged);
    b->merged++;
  }
}
void par_waitBatch(ParBatch *b) {
  for (;;) {
    if (par_pollBatch(b)) return;
    AcquireSRWLockExclusive(&lk);
    while (!b->doneF[b->merged]) SleepConditionVariableSRW(&cvDone, &lk, INFINITE, 0);
    ReleaseSRWLockExclusive(&lk);
  }
}
/* a batch merged: out of the queue */
void par_freeBatch(ParBatch *b) {
  AcquireSRWLockExclusive(&lk);
  ParBatch **p = &qHead, *prev = NULL;
  while (*p && *p != b) { prev = *p; p = &(*p)->next; }
  if (*p) { *p = b->next; if (qTail == b) qTail = prev; }
  WakeAllConditionVariable(&cvWork);
  ReleaseSRWLockExclusive(&lk);
  free(b->doneF); free(b);
}
/* no job started and none running, until par_resume: the main thread changes what the
   workers read (a shared table grown or freed) */
static int pauseDepth = 0;
long g_parPauses = 0;
void par_pause(void) {
  if (!started || pauseDepth++ > 0) return;
  AcquireSRWLockExclusive(&lk);
  paused = true;
  if (running > 0) g_parPauses++;
  while (running > 0) SleepConditionVariableSRW(&cvDone, &lk, INFINITE, 0);
  ReleaseSRWLockExclusive(&lk);
}
void par_resume(void) {
  if (!started || --pauseDepth > 0) return;
  AcquireSRWLockExclusive(&lk);
  paused = false;
  WakeAllConditionVariable(&cvWork);
  ReleaseSRWLockExclusive(&lk);
}
/* every worker asleep (none in a job or freeing its own) */
static void waitIdle(void) {
  AcquireSRWLockExclusive(&lk);
  while (busy > 0 || running > 0) SleepConditionVariableSRW(&cvDone, &lk, INFINITE, 0);
  ReleaseSRWLockExclusive(&lk);
}
/* proofs in a worker or queued: the main thread may not change what they read */
bool par_active(void) {
  if (!started) return false;
  AcquireSRWLockShared(&lk); bool r = qHead != NULL || running > 0; ReleaseSRWLockShared(&lk);
  return r;
}

/* as before overlap: the jobs, done(k) in order, then the workers idle */
static ParJobFn runFn; static void (*runDone)(int);
static void runJob(ParBatch *b, int k) { (void)b; runFn(k); }
static void runDoneB(ParBatch *b, int k) { (void)b; runDone(k); }
static void runB(int njobs, ParJobFn fn, void (*done)(int job), bool alone) {
  runFn = fn; runDone = done;
  ParBatch *b = par_submit(njobs, runJob, runDoneB, NULL, alone);
  par_waitBatch(b);
  par_freeBatch(b);
  waitIdle();
}
void par_run(int njobs, ParJobFn fn, void (*done)(int job)) { runB(njobs, fn, done, false); }
void par_runAlone(int njobs, ParJobFn fn, void (*done)(int job)) { runB(njobs, fn, done, true); }
