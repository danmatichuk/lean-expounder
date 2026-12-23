# the whole Lean proof built, exported, listed (er11), then the 143 names
export PYTHONUTF8=1
N=60 TH=12 bash lb.sh OAI Bridge.GRHPort > lb_r6.log 2>&1; grep -a "^error\|completed" lb_r6.log | cut -c1-400; grep -q "completed successfully" lb_r6.log || exit 1
D=mod_r6 bash export435.sh && python relist.py ../mod_r6 er5.list er11a.list impl_r6 deps_e5.tsv deps_e10.tsv nr6.txt nr11.txt | grep "KEPT\|CHANGED\|not in\|needed"
sed "s#[^ ]*np_er/\(OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic.impl.sexp\)#CODE/leanabelle-universes/solver/np_r4/\1#" er11a.list > er11.list; cmp impl_r4/OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic.impl.sexp impl_r6/OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic.impl.sexp && echo Geodesic same; wc -l er11.list
bash runc.sh c10 confK.sh lift_K.txt; grep "fails @\|raised" c10.f | cut -c1-260| sed 's/OAI.NumberTheory.Transcendence/T/g;s/OAI.NumberTheory.ExtendedRiemannHypothesis/E/g' | head -60
