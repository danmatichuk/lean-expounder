#!/bin/bash
# test_small.sh: rounds on the small proof of small_export.py, in a folder of its own. EXPOUNDER, SOLVER as in level_round.sh. R=<folder>: a
# round's conf.sh, else the settings below. t1 solves all modules (one of them added, from New.impl.sexp), t2 to t5 only one and take the
# others from t1's level file, t6 has the added module's file in changed/ in place of a level file of the input. Every declaration must be solved, and be the same in all; the export with each level file must check.
here="$(cd "$(dirname "$0")" && pwd)"; X=${EXPOUNDER:?}; : ${SOLVER:?}; [ -z "$R" ] || R="$(cd "$R" && pwd)"; cmp="python -I ${COMPARE:-$(dirname "$X")/tools/compare_hashes.py}"
t="$(mktemp -d)"; trap 'rm -rf "$t"' EXIT; cd "$t" || exit 1; bad=0; no() { echo "FAILED: $*"; bad=1; }
python "$here/small_export.py" . || exit 1; cp "$here/same.txt" "$here/nothm.txt" .
mkdir r_t1; : > r_t1/lift.txt; { sed -n 's/^ //p' x.modules; for q in '' OAI.; do for k in X W V X1 W1 V1; do echo New.${q}use$k; done; done; } > r_t1/need.txt
[ -n "$R" ] && cp "$R/conf.sh" r_t1/ || echo 'export MLCHECK_RL_CUMUL=1 MLCHECK_RL_ALT=1 MLCHECK_RL_NOINST=1 MLCHECK_RL_NOIRR=1 MLCHECK_RL_POLYTHM=OAI. MLCHECK_RL_POLYDEF=OAI. MLCHECK_RL_POLYIND=OAI. MLCHECK_RL_WIDEFIELD=OAI. MLCHECK_RL_POLYCANON=def: MLCHECK_CUM_NOTHM=@nothm.txt MLCHECK_CUM_SAME=@same.txt' > r_t1/conf.sh
for x in t2 t3 t4 t5 t6; do cp -r r_t1 r_$x; done; export EXPOUNDER SOLVER; W=$(pwd -W 2>/dev/null || pwd)
FROM=from.list bash "$here/level_round.sh" t1 x.ndjson > t1.txt 2>&1 || { tail -5 t1.txt; no "round t1"; exit 1; }
[ "$(tr '\n' ' ' < r_t1/order.txt)" = "A B New.impl C " ] || no "the order: $(tr '\n' ' ' < r_t1/order.txt)"
for x in 't2 C' 't3 B' 't4 New.impl' 't5 A'; do set -- $x; cp r_t1/order.txt r_t1/need.txt r_$1/; echo $2 > $1.mods; INPUT=$W/t1.input.levels.ndjson bash "$here/level_round.sh" $1 x.ndjson $1.mods $W/t1.levels.ndjson > $1.txt 2>&1 || { tail -5 $1.txt; no "round $1"; }; done
mkdir r_t6/changed; cp in/New.impl.sexp in/C.impl.sexp r_t6/changed/; cp r_t1/order.txt r_t1/need.txt r_t6/; ALL=1 bash "$here/level_round.sh" t6 x.ndjson > t6.txt 2>&1 || { tail -5 t6.txt; no "round t6"; }
for x in t1 t2 t3 t4 t5 t6; do
  [ -s $x.solved.hash ] || { no "$x: no level file"; continue; }
  grep -q '^F\|^T' $x.tsv $x.check.tsv && { no "$x: declarations fail"; grep -h '^[FT]' $x.tsv $x.check.tsv | cut -f1-5 | cut -c1-250; }
  [ -s $x.unsolved.txt ] && grep -v '^#' $x.unsolved.txt | grep . && no "$x: not solved"; grep -a 'not given\|HEIGHTS\|seeds fail' $x.out && no "$x: see above"
  s=$($cmp t1.solved.hash $x.solved.hash | grep '^old'); echo "$x: $s"; case $s in *" 0 different, 0 only in new, 0 only in old"*) ;; *) no "$x: other declarations than t1's";; esac
done
[ $bad = 0 ] && echo ok; [ -z "$KEEP" ] || cp -r . "$KEEP"; exit $bad
