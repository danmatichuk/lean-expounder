#!/bin/bash
# [SCAN=scan program] added.sh SMALL [SEMANTIC] [expounder]: the small proof that solver/scripts/test_small.sh leaves (KEEP=SMALL), its level file written by the
# solver: a module New.impl that the export does not have, projections of proofs, height parameters. The export checks with it, tools/derivs.py writes
# every derivation, and src/scan.c names the modules as it does. SEMANTIC: the checkers' folder of that name, whose scripts must take the set then.
s=$(cd "${1:?}" && pwd -W 2>/dev/null || pwd); d="$(cd "$(dirname "$0")/.." && pwd)"; x=${3:-$d/expounder.exe}; t="$(mktemp -d)"; trap 'rm -rf "$t"' EXIT; cd "$t" || exit 1
no() { echo "FAILED: $*"; exit 1; }
tr -d '\r' < $s/r_t1/order.txt | grep -vxFf $s/t1.left.txt | sed "s|^|$s/x.ndjson#|" > list; cp $s/same.txt .; grep -q '#New\.impl$' list || no "the order has no New.impl"
EXPOUND_IMPLEMENTATIONS=1 EXPOUND_STAGES=1 EXPOUND_CTOR_STUCK=0 EXPOUND_CUM_SAME=@same.txt EXPOUND_LEVELS=$s/t1.levels.ndjson EXPOUND_OUT=o.tsv "$x" list > o.txt || no "reading: $(grep -a '^uncaught' o.txt)"
grep '^F' o.tsv && no "declarations fail"
python -I "$d/tools/derivs.py" --exe "$x" --list list --levels $s/t1.levels.ndjson --same same.txt --out d --parts 2 --jobs 1 --heap 1000 --stop 800 > d.txt || { tail -5 d.txt; cut -f1-5 d/failures.tsv 2>/dev/null; no "derivs.py"; }
[ "$(cd d/derivs && echo *.deriv)" = "A.deriv B.deriv C.deriv New.deriv" ] || no "derivations: $(ls d/derivs)"
ls d/derivs/*.deriv > files; c=${SCAN:-$d/scan.exe}; "$c" s files && CONSTS=1 "$c" s files || no scan
[ -z "$2" ] || python "$2/sem_derivs.py" --derivs d/derivs --list d/list --scan s --out o --name N || no "sem_derivs.py"
# only what two theorems need, of the export alone: with the recursor of a structure without projection functions, which a proof's projection is written with
echo $s/x.ndjson > l4; EXPOUND_IMPLEMENTATIONS=1 EXPOUND_THEOREMS=getX,getX1 EXPOUND_OUT=q.tsv "$x" l4 > q.txt; grep '^F' q.tsv && no "EXPOUND_THEOREMS"; grep -q 'need [0-9]* of' q.txt || no "EXPOUND_THEOREMS: $(tail -2 q.txt)"
{ cat list; echo "$s/x.ndjson#New"; } > l3
python -I "$d/tools/derivs.py" --exe "$x" --list l3 --same same.txt --out e > e.txt 2>&1 && no "a module twice was taken"; grep -q 'twice in the list' e.txt || no "$(cat e.txt)"
echo ok
