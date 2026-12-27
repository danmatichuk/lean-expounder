# inc.sh TAG LIST SECS [VAR=..]: the solver from given modules on (LIST from given.py), exports in exp_TAG
T=$1; L=$2; S=$3; shift 3; . ./${CONF:-conf.sh}; cp src/mlcheck.exe mlc_$T.exe; mkdir -p exp_$T
env MLCHECK_ERR_DEPTH=${ERRD:-6} MLCHECK_RELEVEL=1 EXPOUND_MODE=no-universes MLCHECK_NEEDED=$PWD/${NEED:-nr14.txt} MLCHECK_RL_LIFT=$PWD/${LIFTF:-lift_L.txt} MLCHECK_RL_OUT=$(pwd -W)/exp_$T MLCHECK_HEAP_MB=${HEAP:-6000} MLCHECK_OUT=$T.tsv "$@" timeout $S nice -n 19 ./mlc_$T.exe $L > $T.out 2>$T.err
grep -a TOTAL $T.out | cut -c1-160; grep -a "HEIGHTS\|TIMEOUT\| FAIL" $T.out | sed 's/OAI.NumberTheory.ExtendedRiemannHypothesis/E/g; s/OAI.NumberTheory.Transcendence/T/g' | cut -c1-300 | head -${H:-12}
