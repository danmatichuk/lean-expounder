#!/bin/bash
# test_small.sh: rounds on the small proof of small_export.py, in a folder of its own. EXPOUNDER, SOLVER as in level_round.sh. R=<folder>: a
# round's conf.sh, else the settings below. t1 solves all modules (one of them added, from New.impl.sexp), t2 to t5 only one and take the
# others from t1's level file, t6 has the added modules' files in changed/ in place of a level file of the input and solves in one process, t7 and t8 must stop. Every declaration must be solved, and be the same in all; the export with each level file must check.
here="$(cd "$(dirname "$0")" && pwd)"; X=${EXPOUNDER:?}; : ${SOLVER:?}; [ -z "$R" ] || R="$(cd "$R" && pwd)"; cmp="python -I ${COMPARE:-$(dirname "$X")/tools/compare_hashes.py}"
t="$(mktemp -d)"; trap 'rm -rf "$t"' EXIT; cd "$t" || exit 1; bad=0; no() { echo "FAILED: $*"; bad=1; }
python "$here/small_export.py" . || exit 1; cp "$here/same.txt" "$here/nothm.txt" .
mkdir r_t1; : > r_t1/lift.txt; { sed -n 's/^ //p' x.modules; for q in '' OAI.; do for k in X W V X1 W1 V1; do echo New.${q}use$k; done; done; } > r_t1/need.txt
[ -n "$R" ] && cp "$R/conf.sh" r_t1/ || echo 'export MLCHECK_RL_CUMUL=1 MLCHECK_RL_ALT=1 MLCHECK_RL_NOINST=1 MLCHECK_RL_NOIRR=1 MLCHECK_RL_POLYTHM=OAI. MLCHECK_RL_POLYDEF=OAI. MLCHECK_RL_POLYIND=OAI. MLCHECK_RL_WIDEFIELD=OAI. MLCHECK_RL_POLYCANON=def: MLCHECK_CUM_NOTHM=@nothm.txt MLCHECK_CUM_SAME=@same.txt' > r_t1/conf.sh
for x in t2 t3 t4 t5 t6 t7 t8; do cp -r r_t1 r_$x; done; cp r_t1/need.txt need0.txt; export EXPOUNDER SOLVER; W=$(pwd -W 2>/dev/null || pwd)
FROM=from.list bash "$here/level_round.sh" t1 x.ndjson > t1.txt 2>&1 || { tail -5 t1.txt; no "round t1"; exit 1; }
[ "$(tr '\n' ' ' < r_t1/order.txt)" = "A B New.impl Extra.impl C " ] || no "the order: $(tr '\n' ' ' < r_t1/order.txt)"
# constructor, recursor and projections of a structure that got a height parameter have parameters of their own, more than it (as Tensor.Layout.rec
# and NormBoundAt.mk in h7u); with fewer, its uses are bound to one height
[ -n "$R" ] || { s=$(grep -h '^(' exp_t1/A.sexp | sed -n 's/^([a-z]* "OAI\.\([XV]1[.a-z]*\)" (\([^)]*\)).*/\1 \2/p' | awk '{printf "%s %d, ",$1,NF-1}'); [ "$s" = "X1 1, X1.mk 2, X1.rec 6, V1 1, V1.mk 2, V1.h 2, V1.g 2, " ] || no "level parameters: $s"; }
[ "$(cat t1.left.txt)" = Extra.impl ] || no "t1: added modules left out: $(cat t1.left.txt)"
for x in 't2 C' 't3 B' 't4 New.impl' 't5 A'; do set -- $x; cp r_t1/order.txt r_t1/need.txt r_$1/; echo $2 > $1.mods; INPUT=$W/t1.input.levels.ndjson bash "$here/level_round.sh" $1 x.ndjson $1.mods $W/t1.levels.ndjson > $1.txt 2>&1 || { tail -5 $1.txt; no "round $1"; }; grep -q '^1 added modules skipped' $1.txt && cmp -s t1.left.txt $1.left.txt || no "$1: Extra.impl should be skipped"; done
# an added module that the level file lacks for another reason, or with no list of those left out, stops a round
echo C > c.mods; for x in t7 t8; do cp r_t1/order.txt r_t1/need.txt r_$x/; done; grep -v '"module": *"New.impl"' t1.levels.ndjson > lost.levels.ndjson; cp t1.left.txt lost.left.txt; cp t1.levels.ndjson nolist.levels.ndjson
INPUT=$W/t1.input.levels.ndjson bash "$here/level_round.sh" t7 x.ndjson c.mods $W/lost.levels.ndjson > t7.txt 2>&1 && no "t7: New.impl is missing and the round went on"; grep -q '^1 added modules are neither.*: New.impl$' t7.txt || { no "t7:"; tail -3 t7.txt; }
INPUT=$W/t1.input.levels.ndjson bash "$here/level_round.sh" t8 x.ndjson c.mods $W/nolist.levels.ndjson > t8.txt 2>&1 && no "t8: no list of what was left out and the round went on"; grep -q '^1 added modules are neither.*: Extra.impl$' t8.txt || { no "t8:"; tail -3 t8.txt; }
mkdir r_t6/changed; cp in/New.impl.sexp in/Extra.impl.sexp in/C.impl.sexp r_t6/changed/; cp r_t1/order.txt r_t1/need.txt r_t6/; ALL=1 WORKERS=1 bash "$here/level_round.sh" t6 x.ndjson > t6.txt 2>&1 || { tail -5 t6.txt; no "round t6"; }
for x in t1 t2 t3 t4 t5 t6; do
  [ -s $x.solved.hash ] || { no "$x: no level file"; continue; }
  grep -q '^F\|^T' $x.tsv $x.check.tsv && { no "$x: declarations fail"; grep -h '^[FT]' $x.tsv $x.check.tsv | cut -f1-5 | cut -c1-250; }
  [ -s $x.unsolved.txt ] && grep -v '^#' $x.unsolved.txt | grep . && no "$x: not solved"; grep -a 'not given\|HEIGHTS\|seeds fail' $x.out && no "$x: see above"
  s=$($cmp t1.solved.hash $x.solved.hash | grep '^old'); echo "$x: $s"; case $s in *" 0 different, 0 only in new, 0 only in old"*) ;; *) no "$x: other declarations than t1's";; esac
done
# an added module with a structure over a constant that is not there (as Init.Data.Range.Polymorphic.SInt.impl in h7u): nothing of it is in the level
# file, for a round that solves all neither; a round of one module skips it. One whose proof is wrong is another matter: its statement can be used
cp in/Extra.impl.sexp in/Lost.impl.sexp; cp in/Extra.impl.sexp in/Wrong.impl.sexp
printf '(\n(L 0 zero)\n(L 1 succ 0)\n(E 0 const "nowhere" ())\n(E 1 sort 1)\n(E 2 pi 0 1)\n(ind "Lost" () 2 1 0 ("Lost.mk") 0)\n(E 3 const "Lost" ())\n(E 4 bvar 0)\n(E 5 app 3 4)\n(E 6 pi 0 5)\n(ctor "Lost.mk" () 6 "Lost" 1 0)\n)\n' > in/Lost.impl.sexp
printf '(\n(L 0 zero)\n(E 0 sort 0)\n(E 1 bvar 0)\n(E 2 pi 0 1)\n(E 3 lam 0 1)\n(thm "Wrong" () 2 3)\n)\n' > in/Wrong.impl.sexp
for x in 't9 Lost' 'ta Wrong'; do set -- $x; sed "s|\(.*\)Extra.impl.sexp|&\n\1$2.impl.sexp|" from.list > $1.from.list0; for y in $1 $1c; do mkdir r_$y; cp r_t2/conf.sh r_t2/lift.txt r_$y/; cat need0.txt > r_$y/need.txt; echo Wrong >> r_$y/need.txt; done
  SKIPCHECK=1 FROM=$1.from.list0 bash "$here/level_round.sh" $1 x.ndjson > $1.txt 2>&1 || { tail -5 $1.txt; no "round $1"; }; grep -q "^[^#].*$2" $1.unsolved.txt || no "$1: $2 should be unsolved"
  cp r_$1/order.txt r_$1/need.txt r_$1c/; INPUT=$W/$1.input.levels.ndjson bash "$here/level_round.sh" $1c x.ndjson c.mods $W/$1.levels.ndjson > $1c.txt 2>&1; r=$?
  if [ $2 = Lost ]; then [ $r = 0 ] && grep -q '^Lost.impl$' $1.left.txt && cmp -s $1.left.txt $1c.left.txt && cmp -s $1.solved.hash $1c.solved.hash && cmp -s $1.unsolved.txt $1c.unsolved.txt || { no "$1c: a round of one module beside Lost.impl"; tail -3 $1c.txt; }
  else [ $r != 0 ] && grep -q '^1 added modules are neither.*: Wrong.impl$' $1c.txt || { no "$1c: Wrong.impl is missing and the round went on"; tail -3 $1c.txt; }; fi
done
# --mode, and level files of another rule. r_m is t2's: one module to solve
stops() { local t=$1; shift; cp -r r_t2 r_m; bash "$here/level_round.sh" "$@" > m.txt 2>&1 && no "the round went on: $*"; grep -q -- "$t" m.txt || { no "another reason: $*"; tail -3 m.txt; }; rm -rf r_m exp_m states_m m.*; }
I=$W/t1.input.levels.ndjson; for x in t1.levels t1.input.levels; do sed '1s/,"rule":{[^}]*}//' $x.ndjson > old.$x.ndjson; done; sed '1s/limit-stages/size-bounds/' t1.levels.ndjson > strict.levels.ndjson
for x in old strict; do cp t1.left.txt $x.left.txt; cp t1.unsolved.txt $x.unsolved.txt; done; mv old.t1.levels.ndjson old.levels.ndjson
stops 'mode zfc: the level solver does not have its rule' --mode zfc m x.ndjson; stops 'no such mode: zfg' --mode zfg m x.ndjson; stops 'mode lean: nothing to solve' --mode lean m x.ndjson
bash "$here/levels.sh" --mode zfc t1.out.list x.ndjson m.levels.ndjson > m.txt && no "levels.sh --mode zfc"; grep -q 'mode zfc: the level solver' m.txt || no "levels.sh --mode zfc: another reason"
EXPOUND_MODE=lean stops '--mode no-universes, and EXPOUND_MODE=lean' --mode no-universes m x.ndjson
INPUT=$I stops 'old.levels.ndjson does not say which rule' m x.ndjson c.mods $W/old.levels.ndjson; INPUT=$W/old.t1.input.levels.ndjson stops 'input.levels.ndjson does not say which rule' m x.ndjson c.mods $W/t1.levels.ndjson
INPUT=$I stops 'for the rule size-bounds 1, and this run has limit-stages 1' --mode no-universes m x.ndjson c.mods $W/strict.levels.ndjson; INPUT=$W/t1.levels.ndjson stops 'for the rule limit-stages 1, and this run has lean-universes 1' m x.ndjson c.mods $W/t1.levels.ndjson
cp -r r_t2 r_o; INPUT=$W/old.t1.input.levels.ndjson bash "$here/level_round.sh" --mode no-universes o x.ndjson c.mods $W/old.levels.ndjson > o.txt 2>&1 || { tail -5 o.txt; no "a round from files without a rule"; }; cmp t2.levels.ndjson o.levels.ndjson || no "o: another level file than t2's"
[ $bad = 0 ] && echo ok; [ -z "$KEEP" ] || cp -r . "$KEEP"; exit $bad
