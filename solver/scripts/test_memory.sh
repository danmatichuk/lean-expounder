#!/bin/bash
# test_memory.sh: a round that runs out of memory. In each step in turn a program is a stand-in that stops as one without memory does. The round must end with
# an exit status that is not 0, say so, and leave no level file behind that the step did not finish. EXPOUNDER, SOLVER as in level_round.sh.
here="$(cd "$(dirname "$0")" && pwd)"; X=${EXPOUNDER:?}; S=${SOLVER:?}; unset PASS MERGE FROM INPUT; t="$(mktemp -d)"; trap 'rm -rf "$t"' EXIT; cd "$t" || exit 1; bad=0; no() { echo "FAILED: $*"; bad=1; }
python "$here/small_export.py" . || exit 1; cp "$here/same.txt" "$here/nothm.txt" .; w=$(pwd -W 2>/dev/null || pwd); echo OAI.getX1 > results.txt
gcc -O2 -o stop.exe -x c - <<'C' || exit 1
/* stands in for a program: stops when the setting STOP_IF names is there and ends in STOP_AT, else runs the program REAL */
#include <process.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int main(int c, char **v) {
  const char *n = getenv("STOP_IF"), *a = getenv("STOP_AT"), *x = getenv(n); size_t k = strlen(a);
  if (x && strlen(x) >= k && !strcmp(x + strlen(x) - k, a)) { if (!getenv("SILENT")) puts("fatal: out of memory (64 bytes)"); return 3; }
  intptr_t r = _spawnv(_P_WAIT, getenv("REAL"), (const char *const *)v); if (r == -1) perror("stand-in"); return (int)r;
}
C
r() { # name, what it must say, level files that must not be there, settings..
  local n=$1 say=$2 not=$3; shift 3; mkdir r_$n; : > r_$n/lift.txt; { sed -n 's/^ //p' x.modules; for q in '' OAI.; do for k in X W V X1 W1 V1; do echo New.${q}use$k; done; done; } > r_$n/need.txt; echo 'export MLCHECK_RL_CUMUL=1 MLCHECK_CUM_NOTHM=@nothm.txt MLCHECK_CUM_SAME=@same.txt' > r_$n/conf.sh
  env FROM=from.list ALL=1 WORKERS=2 "$@" bash "$here/level_round.sh" $n x.ndjson > $n.txt 2>&1; local e=$?
  [ -z "$say" ] && { [ $e = 0 ] && ! grep -q "[1-9][0-9]* of them needed" $n.txt || { tail -5 $n.txt; no "$n"; }; return; }
  [ $e != 0 ] || no "$n: exit 0"; grep -q "$say" $n.txt || { tail -5 $n.txt; no "$n does not say it"; }; for f in $not; do [ ! -e $n.$f ] || no "$n: $n.$f is there"; done; }
r good '' '' MERGE=results.txt
r solver 'worker .* exit 3: fatal: out of memory' 'levels.ndjson merged.levels.ndjson' SOLVER=$w/stop.exe REAL="$S" STOP_IF=MLCHECK_OUT STOP_AT=0.tsv
r silent 'perhaps for lack of memory' levels.ndjson SOLVER=$w/stop.exe REAL="$S" STOP_IF=MLCHECK_OUT STOP_AT=0.tsv SILENT=1
r one 'fatal: out of memory' levels.ndjson WORKERS=1 SOLVER=$w/stop.exe REAL="$S" STOP_IF=MLCHECK_OUT STOP_AT=one.tsv
r input 'fatal: out of memory' levels.ndjson EXPOUNDER=$w/stop.exe REAL="$X" STOP_IF=EXPOUND_LEVELS_OUT STOP_AT=input.input.levels.ndjson
r level 'fatal: out of memory' 'levels.ndjson merged.levels.ndjson' EXPOUNDER=$w/stop.exe REAL="$X" STOP_IF=EXPOUND_LEVELS_OUT STOP_AT=level.levels.ndjson
r merged 'fatal: out of memory' merged.levels.ndjson MERGE=results.txt EXPOUNDER=$w/stop.exe REAL="$X" STOP_IF=EXPOUND_LEVELS_OUT STOP_AT=merged.merged.levels.ndjson
r check 'fatal: out of memory' '' EXPOUNDER=$w/stop.exe REAL="$X" STOP_IF=EXPOUND_OUT STOP_AT=check.check.tsv; grep -q 'the check did not finish' check.txt || no "check"
[ $bad = 0 ] && echo ok; exit $bad
