# fails.sh TAG [N]: the failures of run TAG, shortened
grep -a "HEIGHTS\| FAIL\|TIMEOUT\|^ *fails @\|raised by" $1.out | sed 's/OAI.NumberTheory.ExtendedRiemannHypothesis/E/g; s/OAI.NumberTheory.Transcendence/T/g; s/(0+1)/1/g; s/(1+1)/2/g; s/(2+1)/3/g' | awk '!a[$0]++' | cut -c1-270 | head -${2:-80}
