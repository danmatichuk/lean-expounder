# pre.sh TAG EXPDIR: mlcheck on what the solver has written so far for TAG.list (no certificates): need run, level proofs, full run
export PYTHONUTF8=1; T=$1; X=$2
while read -r l; do b=$(basename "$l"); [ -f $X/$b ] && echo "$X/$b"; done < $T.list > ${T}m.list; wc -l ${T}m.list
S="MLCHECK_CTOR_STUCK=0 MLCHECK_HEAP_MB=${HEAP:-4000} MLCHECK_DECL_SECONDS=30"; N=60 W=300 bash st.sh ${T}m ${T}m.list 9000 $S MLCHECK_STAGE_NEED=${T}m.need
bash card.sh ${T}m.need ${T}m.list ${T}c ${T}c.list
N=60 W=300 bash st.sh ${T}c ${T}c.list 9000 $S
