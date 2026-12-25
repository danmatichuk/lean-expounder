# test_levels.sh PROOF.ndjson R MODULES: two rounds in this folder, to compare. t1 solves all modules of a small export, t2 only
# MODULES and takes the others from t1's level file. Each level file must give the declarations of the solved modules it was made
# from, and both the same ones. R: a round's folder (conf.sh, lift.txt, need.txt). EXPOUNDER, SOLVER as in level_round.sh; same.txt here.
here="$(cd "$(dirname "$0")" && pwd)"; P=$1; R=$2; M=$3; W=$(pwd -W 2>/dev/null || pwd); X=${EXPOUNDER:?}; cmp="python -I ${COMPARE:-$(dirname "$X")/tools/compare_hashes.py}"
for t in t1 t2; do [ ! -e r_$t ] || { echo "r_$t is there already"; exit 1; }; cp -r "$R" r_$t; done
bash "$here/level_round.sh" t1 "$P" > t1.txt || { cat t1.txt; exit 1; }
INPUT=$W/t1.input.levels.ndjson; [ -e "$INPUT" ] || INPUT=; INPUT=$INPUT bash "$here/level_round.sh" t2 "$P" "$M" $W/t1.levels.ndjson > t2.txt || { cat t2.txt; exit 1; }
export EXPOUND_STAGES=1 EXPOUND_STAGE_NEED=back.need EXPOUND_CTOR_STUCK=0 EXPOUND_CUM_STAGETY=Cardinal,Ordinal EXPOUND_CUM_STAGEVAL=Cardinal,Ordinal EXPOUND_CUM_NOT=Cardinal.univ,Ordinal.univ EXPOUND_CUM_SAME=@${SAME:-same.txt} EXPOUND_IMPLEMENTATIONS=1 EXPOUND_OUT=back.tsv
echo "trusted $P" > back.list; r=0
for t in t1 t2; do
  EXPOUND_LEVELS=$t.levels.ndjson EXPOUND_HASHES=$t.back.hash "$X" back.list > back.log || { tail -5 back.log; exit 1; }
  s=$($cmp $t.solved.hash $t.back.hash | grep '^old'); echo "$t: solved modules, level file: $s"; case $s in *" 0 different"*" 0 only in old"*) ;; *) r=1;; esac
done
s=$($cmp t1.back.hash t2.back.hash | grep '^old'); echo "t1, t2: $s"; case $s in *" 0 different, 0 only in new, 0 only in old"*) ;; *) r=1;; esac
[ $r = 0 ] && echo ok || echo FAILED; exit $r
