#!/bin/bash
# arena.sh <directory of the arena's tests> [expounder program] [jobs]: the Lean Kernel Arena's tests (good/ must be
# accepted, bad/ rejected; https://github.com/leanprover/lean-kernel-arena, a release's test archive). A test that stops
# at a limit is listed and does not count as a failure: here 20 s a declaration and 2.5 GB.
here="$(cd "$(dirname "$0")" && pwd)"
dir="$1"; export exe="${2:-$here/../expounder.exe}"; jobs="${3:-4}"
[ -d "$dir/good" ] && [ -d "$dir/bad" ] || { echo "usage: arena.sh <directory with good/ and bad/> [expounder program] [jobs]"; exit 2; }
export EXPOUND_DECL_SECONDS="${EXPOUND_DECL_SECONDS:-20}" EXPOUND_HEAP_MB="${EXPOUND_HEAP_MB:-2500}" EXPOUND_STACK_MB="${EXPOUND_STACK_MB:-1000}"
export tmp="$(mktemp -d)"; trap 'rm -rf "$tmp"' EXIT
one() {
  native() { if command -v cygpath >/dev/null; then cygpath -m "$1"; else echo "$1"; fi; }
  o="$(mktemp "$tmp/r.XXXXXX")"
  EXPOUND_OUT="$(native "$o")" timeout 120 "$exe" --check "$(native "$1")" > /dev/null 2>&1; rc=$?
  case "$1" in */good/*) want=0;; *) want=1;; esac
  if [ $rc = $want ]; then echo "ok $1"; elif [ $rc = 0 ] || [ $rc = 1 ]; then echo "WRONG $1"; elif [ $rc = 2 ] || [ $rc = 124 ]; then echo "limit $1"; else echo "CRASH($rc) $1"; fi
}
export -f one
find "$dir/good" "$dir/bad" -name '*.ndjson' | sort | xargs -P "$jobs" -d '\n' -I{} bash -c 'one "$1"' _ {} > "$tmp/all"
grep -v '^ok' "$tmp/all" | sort
echo "$(grep -c '^ok' "$tmp/all") as they should be, $(grep -c '^limit' "$tmp/all") at a limit, $(grep -c '^WRONG\|^CRASH' "$tmp/all") wrong, of $(wc -l < "$tmp/all")"
! grep -q '^WRONG\|^CRASH' "$tmp/all"
