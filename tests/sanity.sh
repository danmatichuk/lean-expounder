#!/bin/bash
# sanity.sh <Init.Prelude> [expounder program]: checks tests/sanity.sexp and tests/recs.sexp on top of
# Init.Prelude, a file Init.Prelude.sexp or PROOF.ndjson#Init.Prelude. Every declaration named bad.* must fail, and no other one.
# Init.Prelude must pass by itself: levels that a solver has raised need the mode that they are for (EXPOUND_MODE).
here="$(cd "$(dirname "$0")" && pwd)"
prelude="$1"; exe="${2:-$here/../expounder.exe}"
[ -f "${prelude%#*}" ] || { echo "usage: sanity.sh <Init.Prelude.sexp, or PROOF.ndjson#Init.Prelude> [expounder program]"; exit 2; }
native() { if command -v cygpath >/dev/null; then cygpath -m "$1"; else echo "$1"; fi; }
tmp="$(mktemp -d)"; trap 'rm -rf "$tmp"' EXIT
native "$prelude" > "$tmp/list.txt"; EXPOUND_OUT="$(native "$tmp/p.tsv")" "$exe" "$(native "$tmp/list.txt")" > "$tmp/log" || { tail -5 "$tmp/log"; echo "the run failed"; exit 1; }
n="$(grep -c '^[FT]' "$tmp/p.tsv")"; [ "$n" = 0 ] || { echo "$n declarations of Init.Prelude itself fail in the mode ${EXPOUND_MODE:-lean}: other levels, or another mode is needed"; exit 2; }
for f in "$prelude" "$here/sanity.sexp" "$here/recs.sexp"; do native "$f"; done > "$tmp/list.txt"
EXPOUND_OUT="$(native "$tmp/r.tsv")" "$exe" "$(native "$tmp/list.txt")" > "$tmp/log" || { tail -5 "$tmp/log"; echo "the run failed"; exit 1; }
# Lean accepts none of the bad.* declarations. good.eta says Eq.{1} of Nat -> Nat, which the strict rule has in Type 1
grep -oE '"bad\.[^"]*"' "$here/sanity.sexp" "$here/recs.sexp" -h | tr -d '"' | sort -u > "$tmp/bad"
bad=10; [ "$EXPOUND_MODE" = zfc ] && { bad=11; echo good.eta >> "$tmp/bad"; sort -o "$tmp/bad" "$tmp/bad"; }
awk -F'\t' '$1 == "F" || $1 == "T" { print $3 }' "$tmp/r.tsv" | tr -d '\r' | sort -u > "$tmp/failed"
echo "failed as they should: $(comm -12 "$tmp/bad" "$tmp/failed" | wc -l)"
wrong="$(comm -13 "$tmp/bad" "$tmp/failed")"
[ -z "$wrong" ] || { echo "should have passed:"; echo "$wrong"; exit 1; }
[ "$(wc -l < "$tmp/failed")" = $bad ] || { echo "$bad declarations should fail"; exit 1; }
echo ok
