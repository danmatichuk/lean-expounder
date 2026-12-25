# runc.sh TAG CONF LIFT [NAMES]: the names that ever failed, on the newest export; failures shortened
export DEPS=deps_e10.tsv LIST=er11.list NEED=nr11.txt
CONF=$2 LIFTF=$3 bash small6.sh $1 OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Probes.ComparisonMain ${4:-c1.names} > $1.run 2>&1; tail -5 $1.run
bash fails.sh $1 400 > $1.f; grep -a "HEIGHTS\| FAIL\|TIMEOUT" $1.f | sed 's/OAI.NumberTheory.Transcendence/T/g;s/OAI.NumberTheory.ExtendedRiemannHypothesis/E/g' | cut -c1-260
