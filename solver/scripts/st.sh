# st.sh <tag> <list> <secs> [VAR=..]: the current mlcheck in stage mode on a list of exported modules
tag=$1; l=$2; s=$3; shift 3; cp -f ../CIC/mlcheck/c/mlcheck_st.exe mst_$tag.exe
env MLCHECK_STAGES=1 MLCHECK_CUM_STAGETY=Cardinal,Ordinal MLCHECK_CUM_STAGEVAL=Cardinal,Ordinal MLCHECK_CUM_NOT=Cardinal.univ,Ordinal.univ MLCHECK_CUM_SAME=${SAME-@same.txt} MLCHECK_OUT=$tag.tsv MLCHECK_DECL_SECONDS=30 MLCHECK_NODE_LIMIT=40000000 MLCHECK_STACK_MB=4000 MLCHECK_CTOR_STUCK=0 MLCHECK_HEAP_MB=14000 MLCHECK_TEMP_LIMIT=20000000 "$@" timeout $s ./mst_$tag.exe $l > $tag.out 2>&1; echo "exit $?"
grep -a "TOTAL\|^stage theorems" $tag.out | cut -c1-120; grep -c "^F" $tag.tsv; grep "^F" $tag.tsv | grep -v "unknown constant" | cut -f2,3,5 | cut -c1-${W:-420} | head -${N:-10}
