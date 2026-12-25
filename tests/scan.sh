#!/bin/bash
# scan.sh LIST [scan program]: the three runs of src/scan.c over the derivations of LIST: a later one leaves the tables of those before
l=${1:?a list of derivations}; x=${2:-$(dirname "$0")/../scan.exe}; t="$(mktemp -d)"; trap 'rm -rf "$t"' EXIT
"$x" $t/a "$l" && cat $t/a.*.tsv | md5sum > $t/m; [ "$(wc -l < $t/a.mod.tsv)" -gt 1 ] || { echo "FAILED: no modules"; exit 1; }
tail -n +2 $t/a.decl.tsv | cut -f2 > $t/names; CONSTS=1 "$x" $t/a "$l"; NOPROOFVALUE=1 "$x" $t/a "$l" $t/names
[ -s $t/a.const.tsv ] && [ -s $t/a.use.tsv ] || { echo "FAILED: no constants, no uses"; exit 1; }
cat $t/a.{decl,gap,mod,rule,wrong}.tsv | md5sum | cmp - $t/m && echo ok
