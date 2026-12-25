# card.sh NEED LIST OUTDIR NEWLIST: the generated proofs of level theorems, all level theorems put into the modules
if [ ! -s $1 ]; then cp $2 $4; echo "no level theorems wanted"; exit; fi
python ../CIC/mlcheck/stage_cardinal.py $1 $1.c $2 && python ../CIC/mlcheck/stage_merge.py $1.c $2 $3 $4
