# round.sh N: one round: the solver on the affected modules of round_N.tar.gz, then mlcheck over all 4,809 modules.
# Run in the solver folder that has in/ (from input.tar.gz) and the contents of base.tar.gz. Result: results_N.tar.gz
export PYTHONUTF8=1; T=${1:?which round}; [ -e in/Init.Prelude.impl.sexp ] && [ -d giw ] && [ -d exp_gy ] || { echo "in/, giw/ or exp_gy/ is missing here"; exit 1; }
[ ! -e r_$T ] && [ ! -e exp_$T ] || { echo "r_$T or exp_$T is there already: this round was run before"; exit 1; }
mkdir r_$T exp_$T; tar xzf round_$T.tar.gz -C r_$T || exit 1
# a module that the round brings with it (changed/) takes the place of the one in in/
python - $T <<'P'
import os,sys
T=sys.argv[1]; R='r_'+T; L=R+'/run.list' if os.path.exists(R+'/run.list') else 'giw.list'
def new(p):
    q='%s/changed/%s'%(R,os.path.basename(p)); return q if os.path.exists(q) else p
G=[l.strip() for l in open(L,encoding='utf8') if l.strip()]; O=[]
for l in G:
    if l.startswith('given '): O.append('given '+R+'/'+l[6:] if os.path.exists(R+'/'+l[6:]) else l)
    else: O.append(new('in/'+os.path.basename(l)))
open(T+'.list','w',encoding='utf8',newline='\n').write('\n'.join(O)+'\n')
S={os.path.basename(l) for l in O if not l.startswith('given ')}
B=[os.path.basename(l.strip()) for l in open('er13.list',encoding='utf8') if l.strip()]
Q=[('exp_%s/%s'%(T,b) if b in S else 'trusted exp_gy/%s'%b) for b in B]
# addq.txt: modules to add to the check list, each 'name.sexp<TAB>after:anchor.sexp'
A=[l.split('\t') for l in open(R+'/addq.txt',encoding='utf8').read().splitlines() if l.strip()] if os.path.exists(R+'/addq.txt') else []
for nm,spec in A:
    ent='exp_%s/%s'%(T,nm) if nm in S else 'trusted exp_gy/%s'%nm
    anc=spec.split(':',1)[1]
    pos=next((i for i,q in enumerate(Q) if q.split('/')[-1]==anc),len(Q)-1)
    Q.insert(pos+1,ent)
open(T+'q.list','w',encoding='utf8',newline='\n').write('\n'.join(Q)+'\n')
miss=[p for p in [l.split(' ')[-1] for l in O]+[q[15:] and q.split(' ')[1] for q in Q if q.startswith('trusted ')] if not os.path.exists(p)]
print(len(S),'modules to solve,',len(B),'to check;','missing: '+' '.join(miss[:5]) if miss else 'all files there'); sys.exit(bool(miss))
P
[ $? = 0 ] || exit 1
if [ -e ckw.py ] && [ -e decls.tsv ]; then grep -v "^given " $T.list > $T.solved; echo "widen-name check:"; python ckw.py r_$T/conf.sh decls.tsv $T.solved || exit 1; fi
. r_$T/conf.sh; NEED=nr14.txt; [ -e r_$T/need.txt ] && NEED=r_$T/need.txt; date
env MLCHECK_ERR_DEPTH=6 MLCHECK_RELEVEL=1 EXPOUND_MODE=no-universes MLCHECK_NEEDED=$PWD/$NEED MLCHECK_RL_LIFT=$PWD/r_$T/lift.txt MLCHECK_RL_OUT=$(pwd -W)/exp_$T MLCHECK_HEAP_MB=6000 MLCHECK_OUT=$T.tsv timeout ${SECS:-3000} r_$T/mlcheck.exe $T.list > $T.out 2>$T.err; echo "solver: exit $?"; date
grep -a TOTAL $T.out | cut -c1-160
env MLCHECK_STAGES=1 MLCHECK_CUM_STAGETY=Cardinal,Ordinal MLCHECK_CUM_STAGEVAL=Cardinal,Ordinal MLCHECK_CUM_NOT=Cardinal.univ,Ordinal.univ MLCHECK_CUM_SAME=@same.txt MLCHECK_OUT=${T}q.tsv MLCHECK_DECL_SECONDS=30 MLCHECK_NODE_LIMIT=40000000 MLCHECK_STACK_MB=1500 MLCHECK_CTOR_STUCK=0 MLCHECK_HEAP_MB=14000 MLCHECK_TEMP_LIMIT=20000000 MLCHECK_KEEP_TERMS=0 MLCHECK_STAGE_NEED=${T}q.need MLCHECK_ERR_DEPTH=9 timeout ${SECS:-3000} r_$T/mlcheck_st.exe ${T}q.list > ${T}q.out 2>&1; echo "mlcheck: exit $?"; date
grep -a TOTAL ${T}q.out | cut -c1-160; echo "failing by themselves:"; grep "^[FT]" ${T}q.tsv | grep -v "unknown constant" | cut -f1,3
RES=exp_$T; if [ -n "$LEVELS" ]; then bash "$(dirname "$0")/levels.sh" ${T}q.list "$LEVELS" $T.levels.ndjson && RES="$T.levels.ndjson $T.unsolved.txt" && python "$(dirname "$0")/unsolved.py" $T || echo "no level file: the modules in exp_$T are packed"; fi   # LEVELS=<proof.ndjson>, Lean's export: one level file in the place of exp_$T; EXPOUNDER, PASS: see levels.sh
tar czf results_$T.tar.gz $T.list $T.out $T.err $T.tsv ${T}q.out ${T}q.tsv $RES && ls -la results_$T.tar.gz
