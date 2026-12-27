#!/bin/bash
# test_uses.sh: a module X and its X.impl, solved by parallel.py with a list of uses (KEYS) that lacks the edge from X to X.impl. Whatever the order in
# which they come, the round must stop and name both, and count no declaration as unsolved. With the edge, every order gives the levels of one
# process. SOLVER as in level_round.sh. That a changed X.impl has X solved again: test_reuse.sh.
: ${SOLVER:?}; here="$(cd "$(dirname "$0")" && pwd)"; t="$(mktemp -d)"; trap 'rm -rf "$t"' EXIT; cd "$t" || exit 1; bad=0; no() { echo "FAILED: $*"; bad=1; }
printf '(\n(L 0 zero)\n(L 1 succ 0)\n(E 0 sort 1)\n(axiom "N" () 0)\n(E 1 const "N" ())\n(axiom "n" () 1)\n)\n' > Base.sexp
printf '(\n(L 0 zero)\n(L 1 succ 0)\n(E 0 sort 1)\n(E 1 const "N" ())\n(def "Obj" () 0 1 abbrev)\n)\n' > X.impl.sexp
printf '(\n(E 0 const "Obj" ())\n(E 1 const "n" ())\n(def "x" () 0 1 abbrev)\n)\n' > X.sexp
printf '(\n(E 0 const "N" ())\n(E 1 const "n" ())\n(def "y" () 0 1 abbrev)\n)\n' > Y.sexp
printf 'Base.sexp\nX.impl.sexp\nX.sexp\nY.sexp\n' > x.list
printf 'module\tBase\t1\nmodule\tX.impl\t2\tBase\nmodule\tX\t3\tBase\tX.impl\nmodule\tY\t4\tBase\n' > right.tsv
printf 'module\tBase\t1\nmodule\tX.impl\t2\tBase\nmodule\tX\t3\tBase\nmodule\tY\t4\tBase\n' > lacks.tsv
time_() { printf 'M\tBase\t1\t1\t0\t0\t0\t0\t1.0\nM\tX.impl\t1\t1\t0\t0\t0\t0\t%s\nM\tX\t1\t1\t0\t0\t0\t0\t%s\nM\tY\t1\t1\t0\t0\t0\t0\t1.0\n' $1 $2; }; time_ 1.0 50.0 > first.times; time_ 50.0 1.0 > after.times   # the longest comes first
go() { local n=$1 k=$2; shift 2; mkdir $n; env MLCHECK_RELEVEL=1 EXPOUND_MODE=no-universes MLCHECK_RL_CUMUL=1 MLCHECK_RL_OUT=$n MLCHECK_OUT=$n.tsv KEYS=$k.tsv STATES=st_$n "$@" python "$here/parallel.py" x.list > $n.out 2>&1; }
env MLCHECK_RELEVEL=1 EXPOUND_MODE=no-universes MLCHECK_RL_CUMUL=1 MLCHECK_RL_OUT=one MLCHECK_OUT=one.tsv bash -c 'mkdir one; "$SOLVER" x.list' > one.out 2>&1 || no "one process"
same() { local m; for m in Base X.impl X Y; do cmp -s one/$m.sexp $1/$m.sexp || no "$1: $m is not as from one process"; done; grep '^[FT]' $1.tsv && no "$1: not solved"; }
stops() { grep -q "^uncaught exception: parallel.py: X asked for $2 of X.impl, which lacks.tsv does not have" $1.out && ! grep -q '^TOTAL' $1.out || { no "$1: the round should stop and name X and X.impl"; tail -3 $1.out; }; }
go r1 right WORKERS=1 TIMES=first.times || no "r1"; same r1
for w in 2 3; do for s in 1 2 3 4; do go r$w$s right WORKERS=$w SEED=$s TIMES=first.times || no "r$w$s"; same r$w$s; done; done
go before lacks WORKERS=1 TIMES=first.times && no "before: the round went on"; stops before Obj              # X comes first: Obj is not there
go after lacks WORKERS=1 TIMES=after.times && no "after: the round went on"; stops after 'a declaration'     # the process has X.impl, by chance
for s in 1 2 3 4 5 6; do go l$s lacks WORKERS=3 SEED=$s && no "l$s: the round went on"; stops l$s '[Oa][^ ]*\( declaration\)*'; done
[ $bad = 0 ] && echo ok; [ -z "$KEEP" ] || cp -r . "$KEEP"; exit $bad
