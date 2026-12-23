#!/bin/bash
# exports the Lean copy lean435 (changed proofs) as export-erh.sh of leanabelle-alt does; into ../$D (mod_r)
cd CODE/leanabelle-universes/lean435; D=${D:-mod_r}
export ELAN_HOME='elan' PATH="elan/bin:$PATH" LEAN_NUM_THREADS=4
sed "s|CODE/leanabelle-alt/mod_erh|CODE/leanabelle-universes/$D|" CODE/leanabelle-alt/ConeErh.lean > ../ConeR.lean; mkdir -p ../$D
P=$(lake env printenv LEAN_PATH)
LEAN_PATH="$P;CODE\\grh-lean\\cic-tools3" nice -n 10 lean --tstack=400000 ../ConeR.lean > ../ConeR.log 2>&1
echo "export exit $?"; tail -n 3 ../ConeR.log | cut -c1-300
