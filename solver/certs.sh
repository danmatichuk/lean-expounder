# certs.sh TAG: from the solver's exp_TAG (list TAG.list, needed TAG.need): level theorems with proofs, unused types out, certificates in cert_TAG, list TAGx.list
export PYTHONUTF8=1; T=$1; X=${X:-exp_$1}; shift
while read -r l; do b=$(basename "$l"); [ -f $X/$b ] && echo "$X/$b"; done < $T.list > ${T}m.list
S="MLCHECK_CTOR_STUCK=0"; bash st.sh ${T}m ${T}m.list ${SECS:-1500} $S MLCHECK_STAGE_NEED=${T}m.need "$@" | cut -c1-160
bash card.sh ${T}m.need ${T}m.list ${T}c ${T}c.list
python dropind.py ${T}c.list ${T}x ${T}y.list; python splitcard.py ${T}y.list ${T}x2 ${T}x.list
rm -rf cert_$T; mkdir -p cert_$T
bash st.sh ${T}x ${T}x.list ${SECS:-3000} $S MLCHECK_CERT_INFER=1 MLCHECK_LAZY_TY=1 MLCHECK_CERT_FORGET=1 MLCHECK_CERT_DIR=$(pwd -W)/cert_$T "$@" | cut -c1-160
