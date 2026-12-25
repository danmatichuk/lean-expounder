#!/bin/bash
# build_export.sh <program>: compiles ExportProof.lean with the Lean of the current directory's toolchain (elan)
here="$(cd "$(dirname "$0")" && pwd)"; out="${1:?usage: build_export.sh <program>}"
native() { if command -v cygpath >/dev/null; then cygpath -m "$1"; else echo "$1"; fi; }
root="$(lean --print-prefix)"; tmp="$(mktemp -d)"; trap 'rm -rf "$tmp"' EXIT
lean -c "$(native "$tmp/ExportProof.c")" "$(native "$here/ExportProof.lean")" &&
leanc -O3 -o "$(native "$out")" "$(native "$tmp/ExportProof.c")" "$(native "$root/lib/lean/libLeanExport.a")"
