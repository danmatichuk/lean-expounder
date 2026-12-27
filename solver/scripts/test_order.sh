#!/bin/bash
# test_order.sh: a worker of a parallel run (parallel.py) goes back to a module that comes before one it has solved. What the later one left
# behind must not be seen there. In Late the term f n, which both use, is what z : L of Mid unfolds to, so its type is L, which Early does not
# have. SOLVER as in level_round.sh. Early must be solved, with the same levels, before and after Late.
: ${SOLVER:?}; t="$(mktemp -d)"; trap 'rm -rf "$t"' EXIT; cd "$t" || exit 1; bad=0
cat > Base.sexp <<'S'
(
(L 0 zero)
(L 1 succ 0)
(E 0 sort 1)
(axiom "N" () 0)
(E 1 const "N" ())
(axiom "n" () 1)
(ind "U" () 0 0 0 ("U.mk") 0)
(E 2 const "U" ())
(ctor "U.mk" () 2 "U" 0 0)
(E 3 pi 1 0)
(E 4 lam 1 2)
(def "F" () 3 4 abbrev)
(E 5 const "F" ())
(E 6 bvar 0)
(E 7 app 5 6)
(E 8 pi 1 7)
(axiom "f" () 8)
(E 9 lam 1 7)
(def "G" () 3 9 abbrev)
(E 10 sort 0)
(E 11 pi 2 10)
(axiom "P" () 11)
(E 12 const "P" ())
(E 13 const "U.mk" ())
(E 14 app 12 13)
(axiom "p" () 14)
)
S
cat > Early.sexp <<'S'
(
(E 0 const "P" ())
(E 1 const "f" ())
(E 2 const "n" ())
(E 3 app 1 2)
(E 4 app 0 3)
(E 5 const "p" ())
(thm "early" () 4 5)
)
S
cat > Mid.sexp <<'S'
(
(L 0 zero)
(L 1 succ 0)
(E 0 sort 1)
(E 1 const "G" ())
(E 2 const "n" ())
(E 3 app 1 2)
(def "L" () 0 3 abbrev)
(E 4 const "L" ())
(E 5 const "f" ())
(E 6 app 5 2)
(def "z" () 4 6 abbrev)
)
S
cat > Late.sexp <<'S'
(
(E 0 const "P" ())
(E 1 const "z" ())
(E 2 app 0 1)
(E 3 const "p" ())
(thm "late" () 2 3)
)
S
go() { local n=$1 m; shift; mkdir $n; for m in $*; do case $m in Base) echo "1		Base.sexp";; Early) echo "2		Early.sexp";; Mid) echo "3		Mid.sexp";; Late) echo "4		Late.sexp";; esac; done > $n.jobs
  env MLCHECK_RELEVEL=1 EXPOUND_MODE=no-universes MLCHECK_RL_CUMUL=1 MLCHECK_RL_OUT=$n MLCHECK_OUT=$n.tsv "$SOLVER" --worker < $n.jobs > $n.out 2>&1 || { echo "FAILED: $n: exit $?"; tail -3 $n.out; bad=1; }
  [ "$(grep -c '^M' $n.tsv)" = 4 ] || { echo "FAILED: $n: not four modules"; tail -3 $n.out; bad=1; }
  if grep '^[FT]' $n.tsv; then echo "FAILED: $n: the above is not solved"; bad=1; fi; }
go listed Base Early Mid Late; go back Base Mid Late Early
for m in Base Early Mid Late; do cmp listed/$m.sexp back/$m.sexp || { echo "FAILED: $m is not the same after another order"; bad=1; }; done
[ $bad = 0 ] && echo ok; exit $bad
