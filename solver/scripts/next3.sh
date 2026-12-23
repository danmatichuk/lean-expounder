# the whole Lean proof built, exported, listed (er13), then the 143 names
export PYTHONUTF8=1
N=60 TH=8 bash lb.sh OAI Bridge.GRHPort > lb_r8.log 2>&1; grep -a "^error\|completed" lb_r8.log | cut -c1-400; grep -q "completed successfully" lb_r8.log || exit 1
D=mod_r8 bash export435.sh && python relist.py ../mod_r8 er5.list er13a.list impl_r8 deps_e5.tsv deps_e12.tsv nr6.txt nr13.txt | grep "KEPT\|CHANGED\|not in\|needed"
sed "s#[^ ]*np_er/\(OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic.impl.sexp\)#CODE/leanabelle-universes/solver/np_r4/\1#" er13a.list > er13.list; cmp impl_r4/OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic.impl.sexp impl_r8/OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic.impl.sexp && echo Geodesic same; wc -l er13.list
export DEPS=deps_e12.tsv LIST=er13.list NEED=nr13.txt
CONF=confK.sh LIFTF=lift_K.txt bash small6.sh h4 OAI.NumberTheory.Transcendence.Schanuel.Cube.Amplification h4.names | tail -2; bash fails.sh h4 60 | cut -c1-900
for n in T.Schanuel.Cube.rough T.Schanuel.Cube.Good.rough; do bash shw.sh h4 9000000 $n 2>/dev/null | grep -o "Price.pull.{[^}]*}\|Price.width.{[^}]*}\|Sum.{[^}]*}" | sort | uniq -c; done
