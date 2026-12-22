# g.sh <tag> <n> : the first n modules of exp4: theorems wanted, put in, checked
t=$1; head -$2 allr.list | sed "s#.*/#$(pwd -W)/exp5/#" > $t.list
N=6 bash st.sh $t $t.list 110 MLCHECK_STAGE_NEED=$t.need; grep -a "no theorem for\|_stage: FAIL" $t.out | cut -c1-150 | head -20
python ../CIC/mlcheck/stage_merge.py $t.need $t.list m$t ${t}m.list; N=${N:-20} bash st.sh ${t}m ${t}m.list 110
