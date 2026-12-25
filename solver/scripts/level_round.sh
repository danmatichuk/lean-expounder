# level_round.sh N PROOF.ndjson [MODULES SOLVED.levels.ndjson]: a round from Lean's export to one level file N.levels.ndjson; no .sexp
# export is read. With MODULES (names, one a line) only these are solved, the others are taken from SOLVED, an earlier round's file.
# r_N/ as round.sh unpacks it (conf.sh, lift.txt, mlcheck.exe, need.txt, changed/). EXPOUNDER, PASS: see levels.sh. SKIPCHECK=1: no check.
# Made once and kept: PROOF.hash, and N.input.levels.ndjson (or INPUT), what differs from the export before solving: ImplAux.DPair
# over Nat and Bool replaced (MLCHECK_NPAIR), and the modules in r_N/changed/ with Lean's levels.
here="$(cd "$(dirname "$0")" && pwd)"; N=${1:?which round}; P=${2:?export of Lean}; M=$3; S=$4; X=${EXPOUNDER:?the expounder program}; R=r_$N; W=$(pwd -W 2>/dev/null || pwd)
[ ! -e exp_$N ] || { echo "exp_$N is there already: this round was run before"; exit 1; }; [ -z "$M" ] || [ -e "$S" ] || { echo "no level file with the other modules' levels"; exit 1; }
[ -z "$SOLVER" ] && SOLVER=$R/mlcheck.exe; NEED=$W/$R/need.txt; [ -e "$NEED" ] || NEED=$W/nr14.txt; export EXPOUND_IMPLEMENTATIONS=1; unset EXPOUND_LEVELS EXPOUND_LEVELS_INPUT
python - "$N" "$P" "$M" <<'Y' || exit 1
import os,re,sys
N,P,M=sys.argv[1:]; mods=[l[7:].strip() for l in open(P[:-7]+'.modules',encoding='utf-8') if l.startswith('module ')]; W=os.getcwd().replace('\\','/')
# r_N/changed/<module>[.impl].sexp; one that the export does not have needs its place: order.txt, all modules in checking order
C=os.listdir('r_%s/changed'%N) if os.path.isdir('r_%s/changed'%N) else []; ch={re.sub(r'(\.impl)?\.sexp$','',f):f for f in C}
o='r_%s/order.txt'%N; order=[l.strip() for l in open(o,encoding='utf-8') if l.strip()] if os.path.exists(o) else mods
miss=(set(ch)|set(mods))-set(order)
if miss: sys.exit('modules without a place in the order (r_%s/order.txt): %s'%(N,' '.join(sorted(miss)[:5])))
only={l.strip() for l in open(M,encoding='utf-8') if l.strip()} if M else set(order)
if only-set(order): sys.exit('no such modules: '+' '.join(sorted(only-set(order))[:5]))
def w(f,ls): open(N+f,'w',encoding='utf-8',newline='\n').write(''.join(l+'\n' for l in ls))
w('.npair.list',['%s/r_%s/changed/%s'%(W,N,ch[m]) if m in ch else P+'#'+m for m in order]); w('.order',order); w('.changed',['%s\t%s/r_%s/changed/%s'%(m,W,N,f) for m,f in ch.items()])
w('.list',[('' if m in only else 'given ')+P+'#'+m for m in order]); w('.out.list',[('%s/exp_%s/%s.sexp'%(W,N,m) if m in only else P+'#'+m) for m in order]); print(len(only),'modules to solve of',len(order))
Y
if [ -z "$INPUT" ]; then
  INPUT=$W/$N.input.levels.ndjson
  if [ ! -e "$INPUT" ]; then
    rm -rf $N.npair; mkdir $N.npair
    env -u MLCHECK_RELEVEL MLCHECK_NEEDED=$NEED MLCHECK_NPAIR=$W/$N.npair MLCHECK_OUT=$N.npair.tsv MLCHECK_HEAP_MB=${HEAP:-9000} $SOLVER $N.npair.list > $N.npair.out 2>&1; grep -a TOTAL $N.npair.out | cut -c1-120
    python - $N <<'Y' || exit 1
import os,sys
N=sys.argv[1]; W=os.getcwd().replace('\\','/'); ch=dict(l.rstrip('\n').split('\t') for l in open(N+'.changed',encoding='utf-8')); o=[]
for m in (l.strip() for l in open(N+'.order',encoding='utf-8')):
    for f in ('%s/%s.npair/%s.sexp'%(W,N,m),'%s/%s.npair/%s'%(W,N,os.path.basename(ch.get(m,'-'))),ch.get(m,'')):
        if os.path.isfile(f): o.append(f); break
open(N+'.input.list','w',encoding='utf-8',newline='\n').write(''.join(f+'\n' for f in o)); print(len(o),'modules changed before solving')
Y
    if [ -s $N.input.list ]; then PASS= PLAIN=1 bash "$here/levels.sh" $N.input.list "$P" "$INPUT" || exit 1; else INPUT=; fi
  fi
fi
mkdir exp_$N; . $R/conf.sh; date
env EXPOUND_LEVELS_INPUT="$INPUT" ${M:+EXPOUND_LEVELS="$S"} MLCHECK_ERR_DEPTH=6 MLCHECK_RELEVEL=1 MLCHECK_RL_STAGES=1 MLCHECK_NEEDED=$NEED MLCHECK_RL_LIFT=$W/$R/lift.txt MLCHECK_RL_OUT=$W/exp_$N MLCHECK_HEAP_MB=${HEAP:-9000} MLCHECK_OUT=$N.tsv timeout ${SECS:-20000} $SOLVER $N.list > $N.out 2>$N.err; r=$?; echo "solver: exit $r"; date
grep -a TOTAL $N.out | cut -c1-160; [ $r = 0 ] && grep -qa '^TOTAL' $N.out || { echo "no level file: the solver did not finish"; exit 1; }
env ${M:+EXPOUND_LEVELS="$S"} bash "$here/levels.sh" $N.out.list "$P" $W/$N.levels.ndjson || exit 1
[ -n "$SKIPCHECK" ] && exit 0
# the check: the export with the level file, nothing else
unset ${!MLCHECK_@}
echo "$P" > $N.check.list
env EXPOUND_LEVELS=$W/$N.levels.ndjson EXPOUND_STAGES=1 EXPOUND_STAGE_NEED=$N.need EXPOUND_CTOR_STUCK=0 EXPOUND_CUM_STAGETY=Cardinal,Ordinal EXPOUND_CUM_STAGEVAL=Cardinal,Ordinal EXPOUND_CUM_NOT=Cardinal.univ,Ordinal.univ EXPOUND_CUM_SAME=@${SAME:-same.txt} EXPOUND_NEEDED=$NEED EXPOUND_DECL_SECONDS=30 EXPOUND_NODE_LIMIT=40000000 EXPOUND_TEMP_LIMIT=20000000 EXPOUND_KEEP_TERMS=0 EXPOUND_HEAP_MB=${CHECKHEAP:-14000} EXPOUND_OUT=$N.check.tsv "$X" $N.check.list > $N.check.out 2>&1; echo "check: exit $?"
grep -a TOTAL $N.check.out | cut -c1-160; echo "failing by themselves:"; grep "^[FT]" $N.check.tsv | grep -v "unknown constant" | cut -f1,3
