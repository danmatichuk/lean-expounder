#!/bin/bash
# structures.sh [expounder program]: tests/recs.sexp as derivations, as text and binary: each inductive type, constructor and
# recursor has its (i ...) record right after its declaration, with the numbers of the module, before and after --post -blocks;
# and sources.sha256 of a run on an export names the export and the level file.
here="$(cd "$(dirname "$0")" && pwd)"
exe="$(cd "$(dirname "${1:-$here/../expounder.exe}")" && pwd)/$(basename "${1:-expounder.exe}")"
tmp="$(mktemp -d)"; trap 'rm -rf "$tmp"' EXIT; cd "$tmp" || exit 1
fail() { echo "FAILED: $1"; [ -f "$2" ] && tail -15 "$2"; exit 1; }
cat > M.sexp <<'X'
(
(L 0 zero)
(L 1 param "u")
(L 2 succ 1)
(E 0 sort 2)
(E 1 pi 0 0)
(ind "S" ("u") 1 1 0 ("S.mk") 0)
(E 2 bvar 0)
(E 3 bvar 1)
(E 4 bvar 2)
(E 5 const "S" (1))
(E 6 app 5 4)
(E 7 pi 3 6)
(E 8 pi 2 7)
(E 9 pi 0 8)
(ctor "S.mk" ("u") 9 "S" 1 2)
(E 10 sort 0)
(E 11 pi 10 10)
(E 12 lam 10 2)
(def "f" () 11 12 abbrev)
(E 13 pi 2 3)
(E 14 pi 10 13)
(E 15 lam 2 2)
(E 16 lam 10 15)
(thm "t" () 14 16)
)
X
cat > want.txt <<'X'
(i "S" ind 1 0 ("S.mk") 0)
(i "S.mk" ctor "S" 1 2)
X
export EXPOUND_OUT=r.tsv
echo M.sexp > m.list; mkdir d p
EXPOUND_DERIVATION_DIR=d "$exe" m.list > m.log || fail "the run" m.log
grep -q ' 4 ok, 0 fail' m.log || fail "the module does not check" m.log
[ ! -e d/sources.sha256 ] || fail "sources.sha256 of a run without an export"
check() {   # check <derivation> <what>
  "$exe" --text "$1" | tr -d '\r' > t.txt; grep '^(i ' t.txt | diff - want.txt || fail "$2: the records"
  awk '/^\(i /{ split(p, a, "\""); split($0, b, "\""); if (p !~ /^\(d / || a[2] != b[2]) e = 1 } { p = $0 } END { exit e }' t.txt || fail "$2: a record not after its declaration" t.txt
}
check d/M.deriv "as written"
echo d/M.deriv > p.list; "$exe" --post p p.list -blocks > p.log || fail "--post" p.log
"$exe" --text p/M.deriv | grep -q '^(so "t")' || fail "--post -blocks made no block" p.log
check p/M.deriv "--post -blocks"
echo "structures: a record after each declaration"
cat > x.ndjson <<'X'
{"meta":{"exporter":{"name":"structures.sh","version":"1"},"format":{"version":"3.1.0"},"lean":{"githash":"","version":"4.35.0"}}}
{"in":1,"str":{"pre":0,"str":"T"}}
{"ie":0,"sort":0}
{"axiom":{"name":1,"levelParams":[],"type":0}}
X
printf 'module A\n T\n' > x.modules
echo x.ndjson#A > x.list; mkdir e
EXPOUND_DERIVATION_DIR=e "$exe" x.list > x.log || fail "the export" x.log
EXPOUND_DERIVATION_DIR=e "$exe" x.list > x.log || fail "the export again" x.log
(cd e && ls *.deriv > /dev/null && tr -d '\r' < sources.sha256 | sed 's| \*| *../|' | sha256sum -c --quiet) || fail "sources.sha256" e/sources.sha256
[ "$(wc -l < e/sources.sha256)" = 1 ] || fail "sources.sha256: a line twice" e/sources.sha256
echo "sources.sha256: the export, once"
echo ok
