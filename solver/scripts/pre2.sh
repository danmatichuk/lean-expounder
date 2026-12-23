# pre2.sh TAG EXPDIR: as pre.sh, with a second need run over the level theorems themselves (what those by an equation X_def need)
export PYTHONUTF8=1; T=$1; X=$2
while read -r l; do b=$(basename "$l"); [ -f $X/$b ] && echo "$X/$b"; done < $T.list > ${T}m.list; wc -l ${T}m.list
S="MLCHECK_CTOR_STUCK=0 MLCHECK_KEEP_TERMS=0 MLCHECK_HEAP_MB=${HEAP:-22000} MLCHECK_DECL_SECONDS=30 MLCHECK_ERR_DEPTH=${ED:-6}"; export N=30 W=300
bash st.sh ${T}m ${T}m.list 9000 $S MLCHECK_STAGE_NEED=${T}m.need
bash card.sh ${T}m.need ${T}m.list ${T}c ${T}c.list
bash st.sh ${T}n ${T}c.list 9000 $S MLCHECK_STAGE_NEED=${T}n.need
bash card.sh ${T}n.need ${T}c.list ${T}d ${T}d.list
bash st.sh ${T}d ${T}d.list 9000 $S
