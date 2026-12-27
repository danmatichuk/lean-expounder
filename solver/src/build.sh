#!/bin/bash
# Builds mlcheck.exe (C11, -O2) with gcc from MSYS2 UCRT64; GMP linked statically; and mlmerge.exe (merge.cpp) with g++. The same
# sources give the same file, so a round can tell whether the solver is another one (scripts/reuse.py).
here="$(cd "$(dirname "$0")" && pwd)"
export PATH=/c/msys64/ucrt64/bin:$PATH
cd "$here"
# PROF=1: mlcheck_prof.exe with the sampling profiler (prof.c)
o=mlcheck.exe; [ -z "$PROF" ] || { o=mlcheck_prof.exe; set -- -DPROF prof.c -lwinmm "$@"; }
gcc -std=c11 -O2 -g -Wall -Wno-unused-function -I. -I../../shared -o ${EXE:-$o} util.c level.c term.c cert.c certidx.c tc.c ind.c state.c loader.c ../../shared/ndjson.c ../../shared/mode.c main.c \
  -static -lgmp -Wl,--stack,2147483648 -Wl,--no-insert-timestamp "$@" || exit 1
g++ -std=c++17 -O2 -o mlmerge.exe merge.cpp -static -Wl,--stack,268435456 -Wl,--no-insert-timestamp
