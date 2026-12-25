# the whole Lean proof built, exported, listed (er10), then the 143 names
export PYTHONUTF8=1
N=60 TH=12 bash lb.sh OAI Bridge.GRHPort > lb_r5.log 2>&1; grep -a "^error\|completed" lb_r5.log | cut -c1-400; grep -q "completed successfully" lb_r5.log || exit 1
D=mod_r5 bash export435.sh && python relist.py ../mod_r5 er5.list er10a.list impl_r5 deps_e5.tsv deps_e9.tsv nr6.txt nr10.txt | grep "KEPT\|CHANGED\|not in\|needed"
sed "s#[^ ]*np_er/\(OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic.impl.sexp\)#CODE/leanabelle-universes/solver/np_r4/\1#" er10a.list > er10.list; cmp impl_r4/OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic.impl.sexp impl_r5/OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic.impl.sexp && echo Geodesic same; wc -l er10.list
bash runc.sh c9 confJ.sh lift_J.txt; grep "fails @\|raised" c9.f | cut -c1-260| sed 's/OAI.NumberTheory.Transcendence/T/g;s/OAI.NumberTheory.ExtendedRiemannHypothesis/E/g' | head -60
