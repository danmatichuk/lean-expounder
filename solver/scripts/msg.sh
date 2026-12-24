# msg.sh TAG [W]: the solver's failures and mlcheck's own ones of a round, short
S='s/OAI.NumberTheory.ExtendedRiemannHypothesis/E/g; s/OAI.NumberTheory.Transcendence.Tensor/T/g; s/(((((0+1)+1)+1)+1)+1)/5/g; s/((((0+1)+1)+1)+1)/4/g; s/(((0+1)+1)+1)/3/g; s/((0+1)+1)/2/g; s/(0+1)/1/g'
grep -a "HEIGHTS\|: FAIL" $1.out | sed "$S" | cut -c1-${2:-300} | sort -u; echo "-- mlcheck"; grep "^[FT]" ${1}q.tsv | grep -v "unknown constant" | cut -f3,5 | sed "$S" | cut -c1-${2:-300}
