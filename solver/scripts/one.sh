# one.sh MODULE "NAMES" [VAR=..]: the solver on what NAMES need (${DEPS:-deps_e7.tsv}), up to MODULE; exports in exp_$O, output $O.out
X="Equivalence.symm Equivalence.trans Cardinal.lift_inj Cardinal.lift_sum Cardinal.lift_power Setoid.iseqv Setoid.r $(tr "\n" " " < im.txt)"
. ./${CONF:-conf.sh}; O=${O:-one}; M=$1; N=$2; shift 2
python coneof.py ${DEPS:-deps_e7.tsv} $O.need $N $X > /dev/null; grep "^ImplAux" ${NEED:-nr8.txt} >> $O.need
n=$(grep -n "/$M\.\(impl\.\)\?sexp" ${LIST:-er7.list} | cut -d: -f1); head -$n ${LIST:-er7.list} > $O.list; python prune.py $O.list $O.need; mkdir -p exp_$O; cp src/mlcheck.exe mlc_$O.exe
env MLCHECK_ERR_DEPTH=${ERRD:-6} MLCHECK_RELEVEL=1 EXPOUND_MODE=no-universes MLCHECK_NEEDED=$PWD/$O.need MLCHECK_RL_LIFT=$PWD/${LIFTF:-lift_r.txt} MLCHECK_RL_OUT=$(pwd -W)/exp_$O MLCHECK_HEAP_MB=${HEAP:-9000} MLCHECK_OUT=$O.tsv "$@" timeout ${SECS:-500} ./mlc_$O.exe $O.list > $O.out 2>$O.err
tail -20 $O.out | grep -a " decls, " | tail -1 | cut -c1-100; grep -a "HEIGHTS\|TIMEOUT\| FAIL\|fits" $O.out | cut -c1-300 | head -${H:-8}
