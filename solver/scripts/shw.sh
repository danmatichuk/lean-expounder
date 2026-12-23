# shw.sh TAG WIDTH NAME..: first line(s) of a solved declaration, shortened
T=$1; W=$2; shift 2
for n in "$@"; do n=$(echo "$n" | sed 's/^E\./OAI.NumberTheory.ExtendedRiemannHypothesis./; s/^T\./OAI.NumberTheory.Transcendence./'); f=$(awk -F'\t' -v n="$n" '$2==n{print $1;exit}' ${DEPS:-deps_e6.tsv}); python show.py exp_$T/$f.sexp $n $W | head -${H:-1} | sed 's/OAI.NumberTheory.ExtendedRiemannHypothesis/E/g; s/OAI.NumberTheory.Transcendence/T/g; s/0+1+1+1/3/g; s/0+1+1/2/g; s/0+1/1/g' | cut -c1-$W; done
