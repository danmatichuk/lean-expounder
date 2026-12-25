# why.sh LIST MODULE NEEDED: the level mismatches of one module, all before it trusted
n=$(grep -n "/$2\.\(impl\.\)\?sexp" $1 | cut -d: -f1); head -$n $1 | sed "\$!s/^/trusted /" > why.list; N=0 bash st.sh why why.list 300 MLCHECK_NEEDED=$PWD/$3 MLCHECK_STAGE_NEED=why.need MLCHECK_WHY=1 >/dev/null; grep -a -A4 "why " why.out | cut -c1-${W:-500} | head -${H:-60}
