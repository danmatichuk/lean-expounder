/* A sampling profiler for development builds (not linked into expounder.exe): with
   EXPOUND_SAMPLE=<file>, a thread suspends the main thread every 4 ms and records its
   instruction pointer and the return addresses of up to SAMPLE_DEPTH frames, found with the
   image's unwind tables. At exit the samples are written to the file, one per line, as
   hexadecimal addresses relative to the image base, innermost first; sample.py maps them to
   functions with addr2line. EXPOUND_SAMPLE_FROM=<module>: sampling starts at that module. */
#include <windows.h>
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

#define SAMPLE_DEPTH 48

static HANDLE mainThread;
static uintptr_t *buf;
static size_t nbuf, capbuf;
static volatile LONG running;
static const char *outPath;
static uintptr_t base;
static volatile int g_sample_on = 0;
/* main.c, at each module: sampling begins with the module named by EXPOUND_SAMPLE_FROM */
void sample_module(const char *m) {
  const char *from = getenv("EXPOUND_SAMPLE_FROM");
  if (from && strcmp(m, from) == 0) g_sample_on = 1;
}

static void push(uintptr_t x) {
  if (nbuf == capbuf) { capbuf = capbuf ? capbuf * 2 : (1 << 20); buf = realloc(buf, capbuf * sizeof *buf); }
  buf[nbuf++] = x;
}

static int readable(uintptr_t p) {
  MEMORY_BASIC_INFORMATION mi;
  if (!VirtualQuery((void *)p, &mi, sizeof mi)) return 0;
  return mi.State == MEM_COMMIT && !(mi.Protect & (PAGE_NOACCESS | PAGE_GUARD));
}

static DWORD WINAPI sampler(LPVOID arg) {
  (void)arg;
  timeBeginPeriod(1);
  while (running) {
    Sleep(4);   /* every 4 ms: suspending and unwinding each millisecond slowed the run by half */
    if (!g_sample_on) continue;
    if (SuspendThread(mainThread) == (DWORD)-1) continue;
    CONTEXT c; memset(&c, 0, sizeof c); c.ContextFlags = CONTEXT_FULL;
    if (GetThreadContext(mainThread, &c)) {
      /* the frames by the image's unwind tables (.pdata): gcc on x64 does not keep rbp as a
         chain of frames */
      uintptr_t frames[SAMPLE_DEPTH]; int n = 0;
      for (; n < SAMPLE_DEPTH && c.Rip; n++) {
        frames[n] = c.Rip;
        DWORD64 img = 0;
        PRUNTIME_FUNCTION fe = RtlLookupFunctionEntry(c.Rip, &img, NULL);
        if (!fe) {   /* a leaf function: its return address on top of the stack */
          if (!readable(c.Rsp)) break;
          c.Rip = *(DWORD64 *)c.Rsp; c.Rsp += 8;
          continue;
        }
        void *hd; DWORD64 ef;
        RtlVirtualUnwind(UNW_FLAG_NHANDLER, img, c.Rip, fe, &c, &hd, &ef, NULL);
      }
      push((uintptr_t)n);
      for (int i = 0; i < n; i++) push(frames[i]);
    }
    ResumeThread(mainThread);
  }
  return 0;
}

static void dump(void) {
  running = 0;
  FILE *f = fopen(outPath, "w");
  if (!f) return;
  fprintf(f, "base %llx\n", (unsigned long long)base);
  for (size_t i = 0; i < nbuf;) {
    size_t n = buf[i++];
    for (size_t j = 0; j < n && i < nbuf; j++, i++)
      fprintf(f, "%s%llx", j ? " " : "", (unsigned long long)(buf[i] - base));
    fputc('\n', f);
  }
  fclose(f);
}

void sample_start(void) {
  outPath = getenv("EXPOUND_SAMPLE");
  if (!outPath) return;
  base = (uintptr_t)GetModuleHandle(NULL);
  DuplicateHandle(GetCurrentProcess(), GetCurrentThread(), GetCurrentProcess(), &mainThread,
                  THREAD_SUSPEND_RESUME | THREAD_GET_CONTEXT | THREAD_QUERY_INFORMATION, FALSE, 0);
  if (!getenv("EXPOUND_SAMPLE_FROM")) g_sample_on = 1;
  running = 1;
  CreateThread(NULL, 0, sampler, NULL, 0, NULL);
  atexit(dump);
}
