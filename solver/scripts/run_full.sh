# run_full.sh [TAG]: the full solver run (about 1 h, 9 GB; stops itself below 8 GB free), then mlcheck on its output (about 15 min, up to 18 GB)
export PYTHONUTF8=1; T=${1:-gw}; . ./conf.sh; cp src/mlcheck.exe mlc_$T.exe; mkdir -p exp_$T
LIST=er13.list NEEDED=$PWD/nr14.txt MLCHECK_RL_LIFT=$PWD/lift_L.txt MLCHECK_RL_OUT=$(pwd -W)/exp_$T MLCHECK_HEAP_MB=9000 WD_KB=14000000 bash run2.sh $T 40000
grep -a "TOTAL\|WATCHDOG" $T.out | cut -c1-300; cp er13.list $T.list
bash pre2.sh $T exp_$T > pre_$T.log 2>&1; cut -c1-250 pre_$T.log
tar czf results_$T.tar.gz $T.out $T.tsv pre_$T.log ${T}[mnd].tsv ${T}[mn].need $(ls conf.sh lift_L.txt)
