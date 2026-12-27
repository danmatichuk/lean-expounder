# lastone.sh TAG DECL [VAR=..]: the run of one.sh's TAG again, with a trace of DECL's constraints
. ./conf.sh; O=$1; D=$2; shift 2
env MLCHECK_CTRACE_DECL="$D" MLCHECK_RELEVEL=1 EXPOUND_MODE=no-universes MLCHECK_NEEDED=$PWD/$O.need MLCHECK_RL_LIFT=$PWD/lift_r.txt MLCHECK_HEAP_MB=9000 MLCHECK_OUT=$O.t.tsv "$@" timeout ${SECS:-570} ./mlc_$O.exe $O.list > $O.t.out 2> $O.t.err
