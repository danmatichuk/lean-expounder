#!/bin/bash
# Checks module files in order, in one environment, with the C mlcheck (same interface as ../run.sh).
#   run.sh <list file> [heap: ignored, accepted for ../run.sh compatibility] [time limit of the run in seconds]
# The list file names one module file per line (absolute paths), dependencies first.
# Environment: as ../run.sh (MLCHECK_OUT, MLCHECK_CERT, MLCHECK_CERT_REUSE, MLCHECK_DECL_SECONDS, ...).
# Builds mlcheck.exe first if it is missing (build.sh).
here="$(cd "$(dirname "$0")" && pwd)"
list="$1"
limit="${3:-600}"
export MLCHECK_OUT="${MLCHECK_OUT:-$here/results.tsv}"
cd "$here"
if [ ! -x ./mlcheck.exe ]; then ./build.sh || { echo "exit 2"; exit 2; }; fi
# MLCHECK_CERT_REUSE=1 with an existing certificate: the run checks what it lacks and writes its
# records to <cert>.part, appended to the certificate afterwards if the run succeeds
base=""
if [ "$MLCHECK_CERT_REUSE" = 1 ] && [ -n "$MLCHECK_CERT" ] && [ -f "$MLCHECK_CERT" ]; then
  base="$MLCHECK_CERT"
  export MLCHECK_CERT_BASE="$base"
  export MLCHECK_CERT="$base.part"
fi
timeout "$limit" ./mlcheck.exe "$list" </dev/null
rc=$?
if [ -n "$base" ]; then
  if [ "$rc" = 0 ] && [ -f "$base.part" ]; then cat "$base.part" >> "$base"; fi
  rm -f "$base.part"
fi
echo "exit $rc"
