/* A sampling profiler for the solver, only in a build with PROF=1 (build.sh). MLCHECK_PROF=<file>: every
   MLCHECK_PROF_MS (default 5) milliseconds the main thread is stopped, its stack walked by the unwind tables that gcc
   writes, and the addresses written to the file, one stack a line, innermost first, after the module being solved.
   solver/tools/prof.py sums them up by function. */
#include <windows.h>
#include <stdio.h>
#include <stdlib.h>
#include "mlc.h"

static HANDLE mainT; static FILE *out; static int ms = 5;
static volatile const char *cur = "-";
void prof_module(const char *m) { static char names[2][512]; static int k = 0; k ^= 1; snprintf(names[k], sizeof names[k], "%s", m); cur = names[k]; }

#define DEPTH 400
static DWORD WINAPI sampler(LPVOID x) {
  (void)x; static DWORD64 pc[DEPTH]; DWORD64 base = (DWORD64)GetModuleHandle(NULL);
  timeBeginPeriod(1);
  for (;;) {
    Sleep(ms);
    if (SuspendThread(mainT) == (DWORD)-1) return 0;
    CONTEXT c; c.ContextFlags = CONTEXT_FULL; int n = 0;
    if (GetThreadContext(mainT, &c)) while (n < DEPTH && c.Rip) {
      pc[n++] = c.Rip; DWORD64 img; PRUNTIME_FUNCTION f = RtlLookupFunctionEntry(c.Rip, &img, NULL);
      if (!f) { if (n > 1) break; c.Rip = *(DWORD64 *)c.Rsp; c.Rsp += 8; continue; }
      void *h; DWORD64 fr; RtlVirtualUnwind(UNW_FLAG_NHANDLER, img, c.Rip, f, &c, &h, &fr, NULL);
    }
    const char *m = (const char *)cur;
    ResumeThread(mainT);   /* before any output: the thread may hold a lock of the C library */
    fputs(m, out); for (int i = 0; i < n; i++) if (pc[i] >= base && pc[i] < base + 0x4000000) fprintf(out, " %llx", (unsigned long long)(pc[i] - base)); else fputs(" 0", out);
    fputc('\n', out);
  }
}
void prof_start(void) {
  const char *f = getenv("MLCHECK_PROF"); if (!f) return;
  out = fopen(f, "w"); if (!out) return;
  setvbuf(out, NULL, _IOFBF, 1 << 20);
  const char *e = getenv("MLCHECK_PROF_MS"); if (e) ms = atoi(e);
  DuplicateHandle(GetCurrentProcess(), GetCurrentThread(), GetCurrentProcess(), &mainT, 0, FALSE, DUPLICATE_SAME_ACCESS);
  CreateThread(NULL, 1 << 20, sampler, NULL, 0, NULL);
}
void prof_stop(void) { if (out) { fflush(out); } }
