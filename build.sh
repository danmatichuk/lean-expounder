#!/bin/bash
# Builds expounder.exe, scan.exe, bounds.exe and the level solver, solver/src/mlcheck.exe (C11, -O2) with gcc from MSYS2 UCRT64; GMP linked statically.
# OUT=<path> names another program file for the expounder (relative to src). NOSOLVER=1: the expounder alone.
here="$(cd "$(dirname "$0")" && pwd)"
export PATH=/c/msys64/ucrt64/bin:$PATH
cd "$here/src"
gcc -std=c11 -O2 -g -Wall -Wno-unused-function -Wno-misleading-indentation -I. -I../shared -o "${OUT:-../expounder.exe}" util.c level.c term.c derivation.c index.c tc.c ind.c loader.c main.c par.c format.c part.c post.c stages.c wrap.c ../shared/ndjson.c ../shared/mode.c \
  -static -lgmp -Wl,--stack,2147483648 -Wl,--no-insert-timestamp "$@" || exit 1
gcc -std=gnu11 -O2 -w -o "${SCANOUT:-../scan.exe}" scan.c -static -Wl,--no-insert-timestamp || exit 1   # looks at finished derivations: tools/derivs.py needs it
gcc -std=gnu11 -O2 -w -o "${BOUNDSOUT:-../bounds.exe}" ../tools/bounds.c -static -Wl,--no-insert-timestamp || exit 1   # the bounds of the levels, for mode zfc
[ -n "$NOSOLVER" ] || bash "$here/solver/src/build.sh" "$@"
