# mod.sh LIST MODULE [VAR=..]: mlcheck on one module of a list, everything before it trusted
l=$1; m=$2; shift 2; n=$(grep -n "/$m\.\(impl\.\)\?sexp" $l | cut -d: -f1)
head -$((n-1)) $l | sed 's/^\(trusted \)\?/trusted /' > mod_t.list; sed -n ${n}p $l >> mod_t.list
W=${W:-3000} bash st.sh mod_t mod_t.list 600 MLCHECK_KEEP_TERMS=0 MLCHECK_STAGE_NEED=mod_t.need MLCHECK_ERR_DEPTH=${D:-14} "$@"
