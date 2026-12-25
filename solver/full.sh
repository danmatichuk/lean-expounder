# full.sh TAG LIST NEEDED LIFT OUTDIR: a full solver run in the background
. ./conf.sh; cp src/mlcheck.exe mlc_$1.exe; mkdir -p $5
LIST=$2 NEEDED=$PWD/$3 MLCHECK_RL_LIFT=$PWD/$4 MLCHECK_RL_OUT=$(pwd -W)/$5 MLCHECK_HEAP_MB=9000 WD_KB=14000000 nohup bash run2.sh $1 40000 > /dev/null 2>&1 &
