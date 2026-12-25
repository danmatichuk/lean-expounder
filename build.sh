#!/bin/bash
# Builds expounder.exe (C11, -O2) with gcc from MSYS2 UCRT64; GMP linked statically.
# OUT=<path> names another program file (relative to src).
here="$(cd "$(dirname "$0")" && pwd)"
export PATH=/c/msys64/ucrt64/bin:$PATH
cd "$here/src"
gcc -std=c11 -O2 -g -Wall -Wno-unused-function -Wno-misleading-indentation -o "${OUT:-../expounder.exe}" util.c level.c term.c derivation.c index.c tc.c ind.c loader.c main.c par.c format.c part.c post.c stages.c wrap.c ndjson.c \
  -static -lgmp -Wl,--stack,2147483648 "$@"
