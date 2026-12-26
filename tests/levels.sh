#!/bin/bash
# [SOLVER=program] levels.sh [expounder program]: level files. One is written from a small round (a level written in another way, a changed and
# a new declaration, two added modules, a constant that is nowhere), read with its export, and must give the round's
# declarations. Then rounds of which something cannot go into the file: no file may be there and the exit code must not be 0.
here="$(cd "$(dirname "$0")" && pwd)"
exe="$(cd "$(dirname "${1:-$here/../expounder.exe}")" && pwd)/$(basename "${1:-expounder.exe}")"
py=; for q in python3 python; do "$q" -c "" 2>/dev/null && { py=$q; break; }; done; [ -n "$py" ] || { echo "no Python 3"; exit 2; }
tmp="$(mktemp -d)"; trap 'rm -rf "$tmp"' EXIT; cd "$tmp" || exit 1
fail() { echo "FAILED: $1"; [ -f "$2" ] && tail -15 "$2"; exit 1; }
cat > x.ndjson <<'X'
{"meta":{"exporter":{"name":"levels.sh","version":"1"},"format":{"version":"3.1.0"},"lean":{"githash":"","version":"4.35.0"}}}
{"in":1,"str":{"pre":0,"str":"poly"}}
{"in":2,"str":{"pre":0,"str":"u"}}
{"in":3,"str":{"pre":0,"str":"b"}}
{"in":4,"str":{"pre":0,"str":"T"}}
{"il":1,"param":2}
{"ie":0,"sort":1}
{"ie":1,"bvar":0}
{"ie":2,"forallE":{"name":0,"type":0,"body":0,"binderInfo":"default"}}
{"ie":3,"lam":{"name":0,"type":0,"body":1,"binderInfo":"default"}}
{"def":{"name":1,"levelParams":[2],"type":2,"value":3,"hints":"abbrev"}}
{"ie":4,"sort":0}
{"axiom":{"name":4,"levelParams":[],"type":4}}
{"ie":5,"const":{"name":4,"us":[]}}
{"ie":6,"const":{"name":1,"us":[0]}}
{"ie":7,"app":{"fn":6,"arg":5}}
{"def":{"name":3,"levelParams":[],"type":4,"value":5,"hints":"abbrev"}}
X
printf 'module A\n poly\n T\nmodule B\n b\n' > x.modules
# poly's level is max u u, which is equal to u
cat > A.sexp <<'X'
(
(L 0 zero)
(L 1 param "u")
(L 2 max 1 1)
(E 0 sort 2)
(E 1 bvar 0)
(E 2 pi 0 0)
(E 3 lam 0 1)
(def "poly" ("u") 2 3 abbrev)
(E 4 sort 0)
(axiom "T" () 4)
)
X
cat > New.sexp <<'X'
(
(L 0 zero)
(E 0 sort 0)
(E 1 const "poly" (0))
(E 2 const "T" ())
(E 3 app 1 2)
(def "New.d" () 0 3 abbrev)
)
X
cat > First.sexp <<'X'
(
(L 0 zero)
(L 1 succ 0)
(E 0 sort 0)
(E 1 sort 1)
(def "First.d" () 1 0 abbrev)
)
X
cat > B.sexp <<'X'
(
(L 0 zero)
(E 0 sort 0)
(E 1 const "New.d" ())
(def "b" () 0 1 abbrev)
(E 2 const "b" ())
(def "c" () 0 2 abbrev)
(E 3 const "nowhere" ())
(def "waits" () 0 3 abbrev)
)
X
printf 'trusted x.ndjson\n' > x.list
printf 'trusted First.sexp\ntrusted A.sexp\ntrusted New.sexp\ntrusted B.sexp\n' > round.list
export EXPOUND_OUT=r.tsv
EXPOUND_HASHES=x.hash "$exe" x.list > x.log || fail "the export" x.log
write() { EXPOUND_HASHES=round.hash EXPOUND_LEVELS_FROM=x.ndjson EXPOUND_LEVELS_HASHES=x.hash EXPOUND_LEVELS_OUT="$2" "$exe" "$1" > w.log; }
write round.list x.levels.ndjson || fail "writing the level file" w.log
[ -f x.levels.ndjson ] || fail "no level file" w.log
grep -q '^level file: 2 declarations of the export replaced, 4 new, 2 modules added' w.log || fail "other counts" w.log
EXPOUND_LEVELS=x.levels.ndjson EXPOUND_HASHES=got.hash "$exe" x.list > g.log || fail "reading the level file" g.log
"$py" "$here/../tools/compare_hashes.py" round.hash got.hash > c.log || fail "other declarations than the round's" c.log
grep -q '^old 7, new 7: 7 the same' c.log || fail "other declarations than the round's" c.log
[ "$(grep '^M' r.tsv | cut -f2 | tr -d '\r' | tr '\n' ' ')" = "First A New B " ] || fail "the order of the modules" r.tsv
echo "export and level file: the round's declarations"
"$py" - <<'P' || fail "an entry of the level file is there twice, or in the export"
import json
def entries(p): return [json.dumps({k: v for k, v in o.items() if k not in ('ie', 'il', 'in')}, sort_keys=True) for o in map(json.loads, open(p)) if 'ie' in o or 'il' in o or 'in' in o]
x, l = entries('x.ndjson'), entries('x.levels.ndjson')
assert l and len(set(l)) == len(l) and not set(l) & set(x)
P
echo "level file: no entry twice, none of the export's"
# one written from another: a module solved again, the others as that file has them
printf 'trusted x.ndjson#First\ntrusted x.ndjson#A\ntrusted New.sexp\ntrusted x.ndjson#B\n' > next.list
EXPOUND_LEVELS=x.levels.ndjson write next.list y.levels.ndjson || fail "a level file from another one" w.log
"$py" "$here/../tools/compare_hashes.py" got.hash round.hash > c.log; grep -q '^old 7, new 7: 7 the same' c.log || fail "from another level file: other declarations" c.log
EXPOUND_LEVELS=y.levels.ndjson EXPOUND_HASHES=got.hash EXPOUND_LEVELS_INPUT=x.levels.ndjson "$exe" x.list > g.log || fail "reading the second level file" g.log
"$py" "$here/../tools/compare_hashes.py" round.hash got.hash > c.log; grep -q '^old 7, new 7: 7 the same' c.log || fail "the second level file: other declarations" c.log
echo "a level file from another one: the same declarations"

# what cannot go into the file
printf '(\n(L 0 zero)\n(E 0 what 0)\n)\n' > Broken.sexp
printf '(\n(L 0 zero)\n(E 0 sort 0)\n(def "odd" () 0)\n)\n' > Odd.sexp
sed 's/"New.d"/"b"/' New.sexp > Twice.sexp
none() {   # none <name> <what the output must say>: round.list with bad.list's lines
  write bad.list bad.levels.ndjson && fail "$1: exit code 0" w.log
  [ -e bad.levels.ndjson ] || [ -e bad.levels.ndjson.part ] && fail "$1: a file was written" w.log
  grep -qF "$2" w.log || fail "$1: not said" w.log
  echo "refused: $1"
}
{ cat round.list; echo 'trusted Broken.sexp'; } > bad.list; none "a module that cannot be read" 'level file: left out: Broken: '
{ cat round.list; echo 'trusted Absent.sexp'; } > bad.list; none "a module that is not there" 'level file: left out: Absent: '
{ cat round.list; echo 'trusted Odd.sexp'; } > bad.list; none "a declaration of an unknown form" 'level file: left out: odd of module Odd: '
{ cat round.list; echo 'trusted Twice.sexp'; } > bad.list; none "a declaration that comes twice" 'level file: left out: b: '
{ cat round.list; echo 'Odd.sexp'; } > bad.list; none "a module that is not trusted" 'level file: left out: Odd: '
EXPOUND_BUDGET=0 none "a run that ends early" 'level file: left out: the rest of the list: '
# a hash file or a level file of another export
cp round.list bad.list; cp x.hash x.keep
sed 's/"str":"b"/"str":"b2"/' x.ndjson > y.ndjson; sed 's/^ b$/ b2/' x.modules > y.modules; echo 'trusted y.ndjson' > y.list
EXPOUND_HASHES=x.hash "$exe" y.list > y.log || fail "the other export" y.log
none "hashes of another export" 'EXPOUND_LEVELS_HASHES was made from another export (y.ndjson, '
EXPOUND_LEVELS=x.levels.ndjson EXPOUND_HASHES=x.hash "$exe" x.list > y.log || fail "reading the level file" y.log
none "hashes of the export with a level file" 'EXPOUND_LEVELS_HASHES was made from the export with a level file'
grep -v '^export' x.keep > x.hash; none "hashes that do not name their export" 'EXPOUND_LEVELS_HASHES does not say which export'
cp x.keep x.hash
EXPOUND_LEVELS=x.levels.ndjson "$exe" y.list > y.log; [ $? != 0 ] || fail "a level file of another export: exit code 0" y.log
grep -qF 'the level file was made from another export than y.ndjson' y.log || fail "a level file of another export: not said" y.log
echo "refused: a level file of another export"
# one made with the implementations in place is refused without them
sed 's/implementations=0/implementations=1/' x.keep > x.hash; write round.list i.levels.ndjson || fail "a level file for the implementations" w.log
EXPOUND_LEVELS=i.levels.ndjson "$exe" x.list > y.log; [ $? != 0 ] || fail "a level file for the implementations, read without: exit code 0" y.log
grep -qF 'the level file was made for EXPOUND_IMPLEMENTATIONS=1' y.log || fail "a level file for the implementations, read without: not said" y.log
echo "refused: a level file for the implementations, without them"
# the rule for the levels: in the first line, that of the run that wrote it; read by a run with the same one. Without it, only where EXPOUND_MODE names one
cp x.keep x.hash; first() { head -1 $1 | grep -qF "\"rule\":{\"name\":\"$2\",\"version\":1}" || fail "$1: the rule $2 is not in the first line"; }
not() {   # not <what the output must say> <settings>: x.ndjson with a level file is refused
  local t=$1; shift; env "$@" "$exe" x.list > y.log 2>&1; [ $? != 0 ] || fail "read: $*" y.log; grep -qF "$t" y.log || fail "another reason: $*" y.log; }
takes() { env "$@" "$exe" x.list > y.log 2>&1 || fail "refused: $*" y.log; }
first x.levels.ndjson lean-universes
for q in 'lean lean-universes' 'no-universes limit-stages' 'zfc size-bounds'; do set -- $q
  EXPOUND_MODE=$1 write round.list $1.levels.ndjson || fail "a level file in the mode $1" w.log; first $1.levels.ndjson $2
  cmp <(tail -n +2 x.levels.ndjson) <(tail -n +2 $1.levels.ndjson) || fail "$1: more than the first line differs"
  sed '1s/,"rule":{[^}]*}//' $1.levels.ndjson > $1.old.ndjson; grep -q '"rule"' $1.old.ndjson && fail "the rule is still there"
  sed '1s/"version":1/"version":2/' $1.levels.ndjson > $1.two.ndjson
  for m in lean no-universes zfc; do
    if [ $m = $1 ]; then takes EXPOUND_MODE=$m EXPOUND_LEVELS=$1.levels.ndjson; else not "for the rule $2 1, and this run has" EXPOUND_MODE=$m EXPOUND_LEVELS=$1.levels.ndjson; fi
    takes EXPOUND_MODE=$m EXPOUND_LEVELS=$1.old.ndjson
  done
  not "for the rule $2 2, and this run has $2 1" EXPOUND_MODE=$1 EXPOUND_LEVELS=$1.two.ndjson
done
takes EXPOUND_LEVELS=lean.levels.ndjson; takes EXPOUND_STAGES=1 EXPOUND_LEVELS=no-universes.levels.ndjson; not 'and this run has lean-universes 1' EXPOUND_LEVELS=no-universes.levels.ndjson
for m in EXPOUND_STAGES=0 EXPOUND_STAGES=1; do not 'does not say which rule' $m EXPOUND_LEVELS=lean.old.ndjson; done
# the solver's input has Lean's levels, whatever it solves for
takes EXPOUND_MODE=no-universes EXPOUND_LEVELS_INPUT=lean.levels.ndjson; takes EXPOUND_MODE=no-universes EXPOUND_LEVELS_INPUT=lean.old.ndjson
not 'does not say which rule' EXPOUND_STAGES=1 EXPOUND_LEVELS_INPUT=lean.old.ndjson
not 'those before solving must be for lean-universes 1' EXPOUND_MODE=no-universes EXPOUND_LEVELS_INPUT=no-universes.levels.ndjson
if [ -n "$SOLVER" ]; then s="$SOLVER"; r=$exe; exe=$s   # the level solver reads them with the same code and its own switch
  takes MLCHECK_RL_STAGES=1 MLCHECK_OUT=s.tsv EXPOUND_LEVELS=no-universes.levels.ndjson EXPOUND_LEVELS_INPUT=lean.levels.ndjson
  not 'for the rule size-bounds 1, and this run has limit-stages 1' EXPOUND_MODE=no-universes MLCHECK_OUT=s.tsv EXPOUND_LEVELS=zfc.levels.ndjson
  not 'does not say which rule' MLCHECK_RL_STAGES=1 MLCHECK_OUT=s.tsv EXPOUND_LEVELS=no-universes.old.ndjson
  not 'MLCHECK_RELEVEL is for no-universes only' EXPOUND_MODE=lean MLCHECK_RELEVEL=1 MLCHECK_OUT=s.tsv; exe=$r
fi
echo "the rule: written, and refused in a run with another one; a file without it is read where the mode is named"
rm x.hash; none "no hashes of the export" 'level file: left out: First: '
echo ok
