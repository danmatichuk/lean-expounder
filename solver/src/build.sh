#!/bin/bash
# Builds mlcheck.exe (C11, -O2) with gcc from MSYS2 UCRT64; GMP linked statically.
here="$(cd "$(dirname "$0")" && pwd)"
export PATH=/c/msys64/ucrt64/bin:$PATH
cd "$here"
gcc -std=c11 -O2 -g -Wall -Wno-unused-function -I. -I../../shared -o mlcheck.exe util.c level.c term.c cert.c certidx.c tc.c ind.c loader.c ../../shared/ndjson.c main.c \
  -static -lgmp -Wl,--stack,2147483648 "$@"
