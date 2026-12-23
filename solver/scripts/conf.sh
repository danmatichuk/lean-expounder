export MLCHECK_CUM_STAGETY=Cardinal,Ordinal MLCHECK_CUM_STAGEVAL=Cardinal,Ordinal MLCHECK_RL_CUMUL=1 MLCHECK_RL_BLAME=all MLCHECK_RL_ALT=1 MLCHECK_RL_NOINST=1
# t <tag> <list> <seconds> [VAR=val..]: a run of the current build on <list>.list/.needed, then its failures
t() { local tag=$1 l=$2 s=$3; shift 3; rm -f mlc_$tag.exe; cp src/mlcheck.exe mlc_$tag.exe; env "$@" LIST=$l.list NEEDED=$PWD/$l.needed bash run2.sh $tag $s >/dev/null 2>&1; echo "== $tag $(tail -1 $tag.out|cut -c1-90) $(grep -a heights: $tag.out | tail -1)"; grep -a "HEIGHTS\|fits, comp\|not checked\|parameters added\|seeds fail\|TIMEOUT" $tag.out | grep -v ": 0 level" | cut -c1-${W:-150} | head -${N:-60}; }
export MLCHECK_CUM_SAME=@same.txt
export MLCHECK_CUM_NOT=Cardinal.univ,Ordinal.univ
export MLCHECK_RL_WIDETYPE=_private.OAI.,OAI.NumberTheory.Transcendence.PeriodRelations.,OAI.NumberTheory.Transcendence.Schanuel.,OAI.NumberTheory.Transcendence.Tensor.,OAI.NumberTheory.ExtendedRiemannHypothesis. MLCHECK_RL_WIDEKEEP=Field,CommSemiring,AddCommMonoid,CommMonoid,CommRing,Semiring
export MLCHECK_RL_NOIRR=1
export MLCHECK_CUM_NOTHM=@nothm.txt
export MLCHECK_NODE_LIMIT=40000000 MLCHECK_DECL_SECONDS=150
export MLCHECK_RL_INDSTRICT=OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup,OAI.NumberTheory.Transcendence.Tensor.Diagonal.Slab,OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Exhibit,OAI.NumberTheory.ExtendedRiemannHypothesis.Bose,OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw,OAI.NumberTheory.ExtendedRiemannHypothesis.Mask,OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange.SimpleMask
export MLCHECK_RL_POLYTHM=${POLYTHM-OAI.,_private.OAI.}
export MLCHECK_RL_POLYDEF=${POLYDEF-OAI.,_private.OAI.}
export MLCHECK_RL_WIDEFIELD=OAI.,_private.OAI.
export MLCHECK_RL_POLYIND=${POLYIND-OAI.,_private.OAI.}
export MLCHECK_RL_POLYFIELD=${POLYFIELD-OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Sensors,OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup,OAI.NumberTheory.Transcendence.Tensor.Diagonal.Slab,OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Exhibit,OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Space,OAI.NumberTheory.Transcendence.Tensor.Wires,OAI.NumberTheory.Transcendence.Tensor.Robust.Book,OAI.NumberTheory.Transcendence.Tensor.Flat.Reso}
export MLCHECK_RL_WIDESKIP=${WIDESKIP-OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData.EnvelopeLaw:4,OAI.NumberTheory.Transcendence.Tensor.Flat.Profile:5^1}
