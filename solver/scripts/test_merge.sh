#!/bin/bash
# test_merge.sh: a round with MERGE on the small proof of small_export.py, in a folder of its own. The merged levels must check as the others do, with fewer
# parameters; N.levels.ndjson is the one of a round without MERGE, and the results keep their parameters. EXPOUNDER, SOLVER, EXPOUND_MODE as in level_round.sh.
here="$(cd "$(dirname "$0")" && pwd)"; X=${EXPOUNDER:?}; : ${SOLVER:?}; G=${MERGER:-$here/../src/mlmerge.exe}; unset PASS MERGE MERGEONLY; t="$(mktemp -d)"; trap 'rm -rf "$t"' EXIT; cd "$t" || exit 1; bad=0; no() { echo "FAILED: $*"; bad=1; }
python "$here/small_export.py" . || exit 1; cp "$here/same.txt" "$here/nothm.txt" .
mkdir r_a; : > r_a/lift.txt; { sed -n 's/^ //p' x.modules; for q in '' OAI.; do for k in X W V X1 W1 V1; do echo New.${q}use$k; done; done; } > r_a/need.txt
echo 'export MLCHECK_RL_CUMUL=1 MLCHECK_RL_ALT=1 MLCHECK_RL_NOINST=1 MLCHECK_RL_NOIRR=1 MLCHECK_RL_POLYTHM=OAI. MLCHECK_RL_POLYDEF=OAI. MLCHECK_RL_POLYIND=OAI. MLCHECK_RL_WIDEFIELD=OAI. MLCHECK_RL_POLYCANON=def: MLCHECK_CUM_NOTHM=@nothm.txt MLCHECK_CUM_SAME=@same.txt' > r_a/conf.sh
for x in b c d e; do cp -r r_a r_$x; done; echo OAI.getX1 > results.txt; echo OAI.nowhere > nowhere.txt
r() { FROM=from.list bash "$here/level_round.sh" "$@" x.ndjson; }
ALL=1 r a > a.txt || { tail -5 a.txt; no "round a"; }
MERGE=results.txt r b > b.txt || { tail -5 b.txt; no "round b"; }
cmp a.levels.ndjson b.levels.ndjson || no "the levels before merging are not those of a round without it"
for x in a b; do grep '^[FT]' $x.check.tsv && no "$x: declarations fail"; done; grep '^all' b.txt
awk -F'\t' 'NR>1 { b+=$4; a+=$5; if ($5>$4) x=1; if ($2=="\"OAI.getX1\"" && $4!=$5) x=1 } END { exit x || a>=b }' b.merged.tsv || no "the number of parameters"
[ "$(cut -f2 a.solved.hash | sort)" = "$(cut -f2 b.merged.solved.hash | sort)" ] || no "other declarations than before"
MERGE=nowhere.txt r c > c.txt && no "a result that is not there"; grep -q 'no declaration.*OAI.nowhere\|no declaration of the modules' c.txt || no "c: another reason"
MERGE=results.txt PASS=true r d > d.txt && no "MERGE with PASS"; echo B > mods; MERGE=results.txt bash "$here/level_round.sh" e x.ndjson mods a.levels.ndjson > e.txt && no "MERGE for some of the modules"
# theorems that nothing needs, about types with merged parameters: the solver leaves them out, so the level file must name them as left out, and one that
# does not is refused (nd_fits). tests/left.sh has the same for a recursor. Without the list of needed names all declarations are read
grep -vx 'OAI.byV\|OAI.byV1' r_a/need.txt > need.f; mkdir r_f; cp r_a/* r_f/; cp need.f r_f/need.txt
MERGE=results.txt r f > f.txt || { tail -5 f.txt; no "round f"; }
grep -q '^{"without":\[[0-9]' f.merged.levels.ndjson || no "f: the level file names nothing as left out"; grep -v '^{"without"' f.merged.levels.ndjson > f.old.levels.ndjson
look() { env ${MODE_:+EXPOUND_MODE=$MODE_} EXPOUND_IMPLEMENTATIONS=1 EXPOUND_CUM_SAME=@same.txt EXPOUND_STOP_UNREAD=1 "$@"; }; MODE_=${EXPOUND_MODE:-no-universes}
echo x.ndjson > x.list; look EXPOUND_LEVELS=f.merged.levels.ndjson EXPOUND_OUT=f1.res "$X" x.list > f1.log 2>&1 || { tail -3 f1.log; no "f: the level file is refused"; }
grep 'wrong number of levels' f1.res && no "f: something does not fit"; grep -q 'OAI.byV1' f1.res && no "f: a theorem that was left out is read"
look EXPOUND_LEVELS=f.old.levels.ndjson EXPOUND_OUT=f2.res "$X" x.list > f2.log 2>&1 && no "f: a level file without its line is taken"; grep -q 'the level file does not go with the export: .*OAI.byV1\?' f2.log || { tail -3 f2.log; no "f: another reason"; }
# with the list the theorems are not wanted, so that file will do, also where a module is only read for the later ones. Named in the list, it fails
sed 's/^module /trusted x.ndjson#/; /^ /d' x.modules > t.list
look EXPOUND_NEEDED=need.f EXPOUND_LEVELS=f.old.levels.ndjson EXPOUND_OUT=f3.res "$X" t.list > f3.log 2>&1 || { tail -3 f3.log; no "f: refused, though nothing wants the theorems"; }; grep '^[FT]' f3.res && no "f: a trusted module's declarations that are not needed were read"
{ cat need.f; echo OAI.byV1; } > need.g; look EXPOUND_NEEDED=need.g EXPOUND_LEVELS=f.merged.levels.ndjson EXPOUND_OUT=f4.res "$X" x.list > f4.log 2>&1; grep -q 'OAI.byV1.*the level file has no levels for it' f4.res || no "f: a needed name that the file leaves out does not fail"
# a list that is not in checking order
tac b.out.list > back.list; mkdir back; "$G" back.list back.tsv -write back > back.txt 2>&1 && no "a list in another order"; grep -q 'not in checking order' back.txt || no "order: another reason"
# Lean's quotient constants and what uses them: a type at one level only
cat > Q.sexp <<'Y'
(
(L 0 zero)
(L 1 param "u")
(L 2 succ 0)
(E 0 sort 1)
(E 1 bvar 0)
(E 2 bvar 1)
(E 3 sort 0)
(E 4 pi 2 3)
(E 5 pi 1 4)
(E 6 pi 5 0)
(E 7 pi 0 6)
(quot "Quot" ("u") 7)
(E 8 sort 2)
(E 9 const "Quot" (2))
(E 10 pi 5 8)
(E 11 pi 8 10)
(def "q" () 11 9 abbrev)
)
Y
echo Q.sexp > q.list; mkdir q; "$G" q.list q.tsv -write q > q.txt 2>&1 || no "Quot"; grep -q '^(quot "Quot" ("u") [0-9]*)' q/Q.sexp || { no "Quot is not as it was"; cat q/Q.sexp; }
for f in q.list q/list; do env -u EXPOUND_MODE EXPOUND_OUT=q.res "$X" $f > q.log 2>&1 || no "$f"; grep '^[FT]' q.res && no "$f: declarations fail"; done
[ $bad = 0 ] && echo ok; exit $bad
