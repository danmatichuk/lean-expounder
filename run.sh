#!/bin/bash
# Checks module files in order, in one environment.
#   run.sh <list file> [ignored] [time limit of the run in seconds]
# The list file names one module file per line (absolute paths), dependencies first.
# Environment: README.md (EXPOUND_OUT, EXPOUND_DERIVATION, EXPOUND_DERIVATION_REUSE, EXPOUND_DECL_SECONDS, ...).
# Builds expounder.exe first if it is missing (build.sh).
here="$(cd "$(dirname "$0")" && pwd)"
list="$1"
limit="${3:-600}"
export EXPOUND_OUT="${EXPOUND_OUT:-$here/results.tsv}"
cd "$here"
if [ ! -x ./expounder.exe ]; then ./build.sh || { echo "exit 2"; exit 2; }; fi
# EXPOUND_DERIVATION_REUSE=1 with an existing derivation: the run checks what it lacks and writes its
# records to <derivation>.part, appended to the derivation afterwards if the run succeeds
base=""
if [ "$EXPOUND_DERIVATION_REUSE" = 1 ] && [ -n "$EXPOUND_DERIVATION" ] && [ -f "$EXPOUND_DERIVATION" ]; then
  base="$EXPOUND_DERIVATION"
  export EXPOUND_DERIVATION_BASE="$base"
  export EXPOUND_DERIVATION="$base.part"
fi
timeout "$limit" ./expounder.exe "$list" </dev/null
rc=$?
if [ -n "$base" ]; then
  if [ "$rc" = 0 ] && [ -f "$base.part" ]; then cat "$base.part" >> "$base"; fi
  rm -f "$base.part"
fi
echo "exit $rc"
