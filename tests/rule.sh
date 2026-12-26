#!/bin/bash
# rule.sh [expounder program]: the rules for the universe levels, a type for each line (tests/rule/, written by make_small.py; expected.tsv says what
# each mode takes): what is taken and what is refused, and the derivations of what is taken. BOUNDS=<tools/bounds.c, built>: the .bnd files, too.
here="$(cd "$(dirname "$0")" && pwd)"
full() { echo "$(cd "$(dirname "$1")" && pwd)/$(basename "$1")"; }
exe="$(full "${1:-$here/../expounder.exe}")"; [ -n "$BOUNDS" ] && BOUNDS="$(full "$BOUNDS")"
tmp="$(mktemp -d)"; trap 'rm -rf "$tmp"' EXIT; cd "$here/rule" || exit 1; t="$tmp"; command -v cygpath > /dev/null && t="$(cygpath -m "$tmp")"
unset ${!EXPOUND_@} ${!MLCHECK_@}; export EXPOUND_OUT=$t/r.tsv
fail() { echo "FAILED: $1"; [ -f "$2" ] && tail -15 "$2"; exit 1; }
k=0; n=0
while IFS=$'\t' read -r c lean nou zfc what; do
  [ "$c" = case ] && continue
  for q in "lean $lean" "no-universes $nou" "zfc $zfc"; do
    m=${q% *}; EXPOUND_MODE=$m "$exe" --check "$c.ndjson" > $tmp/log 2>&1; r=$?
    case "${q#* }$r" in y0) k=$((k+1));; n1) n=$((n+1));; *) fail "$m, $c (${q#* }): exit $r: $what" $tmp/log;; esac
    [ $r = 0 ] || continue
    # its derivation: complete, with the mode's entry; fun x : A => t states A's sort in the mode zfc only
    echo "$c.ndjson" > $tmp/l; EXPOUND_MODE=$m EXPOUND_DERIVATION=$t/$m.$c.deriv EXPOUND_DERIVATION_FORMAT=text "$exe" $t/l > $tmp/log 2>&1 || fail "$m, $c: the derivation" $tmp/log
    grep -q MISSING $tmp/log && fail "$m, $c: a fact without a reason" $tmp/log
    w=2; [ $m = zfc ] && w=4
    tr -d '\r' < $tmp/$m.$c.deriv | grep '^(y [0-9]* lam ' | sed 's/^(y [0-9]* lam [0-9]* [0-9]* (\([^)]*\)).*/\1/' | awk -v w=$w 'NF != w { exit 1 }' || fail "$m, $c: a typing of fun without $w premises" $tmp/$m.$c.deriv
  done
done < expected.tsv
grep -q '^(y [0-9]* lam ' $tmp/zfc.fun.deriv || fail "no typing of fun looked at"
[ "$(head -1 $tmp/zfc.fun.deriv | tr -d '\r')" = '(m "size-bounds" 1)' ] || fail "the entry" $tmp/zfc.fun.deriv
echo "taken as they should be: $k, refused: $n"
if [ -n "$BOUNDS" ]; then
  { for c in fun nat; do echo "M $c"; tr -d '\r' < $tmp/zfc.$c.deriv; done; echo "M old"; tr -d '\r' < $tmp/zfc.fun.deriv | tail -n +2; } > $tmp/in; mkdir $tmp/b
  "$BOUNDS" $t/b < $tmp/in > $tmp/log 2>&1; [ $? = 3 ] || fail "bounds" $tmp/log
  for c in fun nat; do [ "$(head -1 $tmp/b/$c.bnd)" = '(m "size-bounds" 1)' ] && [ "$(grep -c '^(m ' $tmp/b/$c.bnd)" = 1 ] && grep -q '^(b ' $tmp/b/$c.bnd || fail "$c.bnd" $tmp/b/$c.bnd; done
  grep -q '^(m ' $tmp/b/old.bnd && fail "an entry that the derivation does not have"
  printf 'fun\nnat\nold\n' > $tmp/b/bounds.lst; cp -r $tmp/b $tmp/b1; PRIOR=1 "$BOUNDS" $t/b < $tmp/in > $tmp/log 2>&1 || fail "bounds, again" $tmp/log; diff -r $tmp/b $tmp/b1 || fail "bounds changes"
  echo "bounds: the entry first, once"
fi
echo ok
