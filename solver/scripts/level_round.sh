# level_round.sh [--mode MODE] N PROOF.ndjson [MODULES SOLVED.levels.ndjson]: a round from Lean's export to one level file N.levels.ndjson; no .sexp
# export is read. The modules that are as they were in an earlier round of this folder, with all they use, are taken from its level file
# (reuse.py; EARLIER=<level file>: from that round only). ALL=1: every module is solved. The output says how many were reused and why others
# were not, N.reuse.txt says it for each module.
# CHECKSET="EXPOUND_DECL_SECONDS=900 ..": settings for the check at the end, in place of its own.
# With MODULES (names, one a line) only these are solved, the others are taken from SOLVED, an earlier round's file, and nothing is checked.
# r_N/ as round.sh unpacks it (conf.sh, lift.txt, mlcheck.exe, need.txt, changed/). EXPOUNDER, PASS: see levels.sh. SKIPCHECK=1: no check.
# Made once and kept: PROOF.hash, and N.input.levels.ndjson (or INPUT), what differs from the export before solving: ImplAux.DPair
# over Nat and Bool replaced (MLCHECK_NPAIR), and the modules in r_N/changed/ with Lean's levels.
# FROM=<list>: instead, all of an earlier round's input: its .sexp modules with Lean's levels, one a line, in checking order. What
# they have otherwise than the export, or more, is N.input.levels.ndjson; r_N/order.txt is made, and r_N/need.txt cut down to the names
# that they have or r_N/keep.txt names (the whole list is kept as need.all.txt).
# Added modules in which nothing is needed are not in the level file: N.left.txt names them, and a round with that file as SOLVED skips them.
# WORKERS=<number>: so many modules are solved at the same time (parallel.py; default 8, as more gain next to nothing on the whole proof); N.workers.txt
# says when each was. 1: one process, module after module. The levels are the same.
# MODE (mode.sh): the rule that the levels are solved for: no-universes, also without --mode, or zfc. Level files of another rule are refused, an earlier round of
# another rule is not taken; SOLVED or INPUT that does not say its rule needs --mode.
# MERGE=<file with the names of the results, one a line>: after solving, level parameters of a declaration that have the same value in every use become one
# (src/merge.cpp); MERGEONLY=<prefix>,..: only in modules with these prefixes. The outcome is N.merged.levels.ndjson, from the modules of N.merged.list, and
# the check at the end is of that. N.levels.ndjson has all parameters, and is the one for later rounds: which parameters are merged depends on all uses.
# It needs the solved file of every module, so with it nothing is taken over (ALL=1).
# At the end, and in N.unsolved.txt: the declarations that could not be solved, which the level file leaves as Lean has them.
here="$(cd "$(dirname "$0")" && pwd)"; . "$here/mode.sh"
[ $MODE != lean ] || { echo "mode lean: nothing to solve, the export has Lean's own levels"; exit 1; }
if [ -n "$MERGE" ]; then
  [ -s "$MERGE" ] || { echo "MERGE: no names in $MERGE"; exit 1; }; [ -z "$3$PASS" ] || { echo "MERGE is for a round over all modules, without PASS: pass.py comes after it"; exit 1; }
  ALL=1; MERGER=${MERGER:-$here/../src/mlmerge.exe}; [ -e "$MERGER" ] || { echo "no $MERGER: MERGER names the program"; exit 1; }
fi
N=${1:?which round}; P=${2:?export of Lean}; M=$3; S=$4; X=${EXPOUNDER:?the expounder program}; R=r_$N; W=$(pwd -W 2>/dev/null || pwd)
[ ! -e exp_$N ] || { echo "exp_$N is there already: this round was run before"; exit 1; }; [ -z "$M" ] || [ -e "$S" ] || { echo "no level file with the other modules' levels"; exit 1; }
ruled "$S" "$INPUT"
[ -z "$SOLVER" ] && SOLVER=$R/mlcheck.exe; NEED=$W/$R/need.txt; [ -e "$NEED" ] || NEED=$W/nr14.txt; export EXPOUND_IMPLEMENTATIONS=1; unset EXPOUND_LEVELS EXPOUND_LEVELS_INPUT
if [ -n "$FROM" ]; then
  [ -z "$INPUT" ] || { echo "FROM or INPUT, not both"; exit 1; }; INPUT=$W/$N.input.levels.ndjson; grep -v '^given ' "$FROM" > $N.from.list
  if [ ! -e "$INPUT" ] || [ ! -e $R/need.all.txt ]; then
    PASS= bash "$here/levels.sh" --mode lean $N.from.list "$P" "$INPUT" || exit 1
    python - $N "$P" "$INPUT" "$NEED" <<'Y' || exit 1
import json,os,re,sys
N,P,I,D=sys.argv[1:]; R='r_%s/'%N; rd=lambda f:[l.rstrip('\r\n') for l in open(f,encoding='utf-8') if l.strip()]
have={l[7:].strip() for l in open(P[:-7]+'.modules',encoding='utf-8') if l.startswith('module ')}
add={json.loads(l)['module'] for l in open(I,encoding='utf-8') if l.startswith('{"module"')}
raw=[re.sub(r'\.sexp$','',re.split(r'[/\\]',l)[-1]) for l in rd(N+'.from.list')]
order=[m if m in add else re.sub(r'\.impl$','',m) for m in raw]   # an added module may be named X.impl: beside an X of its own
if have-set(order): sys.exit('modules of the export that the list lacks: '+' '.join(sorted(have-set(order))[:5]))
open(R+'order.txt','w',encoding='utf-8',newline='\n').write(''.join(m+'\n' for m in order if m in have or m in add))
names={l.split('\t')[1] for l in open(N+'.input.solved.hash',encoding='utf-8') if l.count('\t')>2}
if os.path.exists(R+'keep.txt'): names|=set(rd(R+'keep.txt'))
need=rd(D); open(R+'need.all.txt','w',encoding='utf-8',newline='\n').write(''.join(n+'\n' for n in need))
cut=[n for n in need if n in names]; open(R+'need.txt','w',encoding='utf-8',newline='\n').write(''.join(n+'\n' for n in cut))
print(len(add),'modules added;',len(cut),'of',len(need),'needed names are there')
Y
  fi
  NEED=$W/$R/need.txt
fi
python - "$N" "$P" "$M" "$S" <<'Y' || exit 1
import json,os,re,sys
N,P,M,S=sys.argv[1:]; mods=[l[7:].strip() for l in open(P[:-7]+'.modules',encoding='utf-8') if l.startswith('module ')]; W=os.getcwd().replace('\\','/')
# r_N/changed/<module>[.impl].sexp; one that the export does not have needs its place: order.txt, all modules in checking order
C=os.listdir('r_%s/changed'%N) if os.path.isdir('r_%s/changed'%N) else []; ch={}
o='r_%s/order.txt'%N; order=[l.strip() for l in open(o,encoding='utf-8') if l.strip()] if os.path.exists(o) else mods
for f in C: m=re.sub(r'\.sexp$','',f); ch[m if m in order else re.sub(r'\.impl$','',m)]=f
miss=(set(ch)|set(mods))-set(order)
if miss: sys.exit('modules without a place in the order (r_%s/order.txt): %s'%(N,' '.join(sorted(miss)[:5])))
only={l.strip() for l in open(M,encoding='utf-8') if l.strip()} if M else set(order)
if only-set(order): sys.exit('no such modules: '+' '.join(sorted(only-set(order))[:5]))
# added modules that the earlier round left out of its level file, as nothing in them is needed (left.py)
old=set(mods)|only; new=[m for m in order if m not in old] if M else []; skip=set()
if new:
    have={json.loads(l)['module'] for l in open(S,encoding='utf-8') if l.startswith('{"module"')}; f=re.sub(r'\.levels\.ndjson$','',S)+'.left.txt'
    left={l.strip() for l in open(f,encoding='utf-8')} if os.path.exists(f) else set(); gone=[m for m in new if m not in have and m not in left]; skip={m for m in new if m not in have}
    if gone: sys.exit('%d added modules are neither in %s nor in %s: %s'%(len(gone),S,f+('' if os.path.exists(f) else ' (which is not there: see left.py)'),' '.join(gone[:5])))
    if skip: print(len(skip),'added modules skipped: nothing in them is needed, the earlier round left them out')
def w(f,ls): open(N+f,'w',encoding='utf-8',newline='\n').write(''.join(l+'\n' for l in ls))
w('.npair.list',['%s/r_%s/changed/%s'%(W,N,ch[m]) if m in ch else P+'#'+m for m in order]); w('.order',order); w('.changed',['%s\t%s/r_%s/changed/%s'%(m,W,N,f) for m,f in ch.items()])
w('.list',[('' if m in only else 'given ')+P+'#'+m for m in order if m not in skip]); w('.out.list',[('%s/exp_%s/%s.sexp'%(W,N,m) if m in only else P+'#'+m) for m in order if m not in skip]); print(len(only),'modules to solve of',len(order))
Y
if [ -z "$INPUT" ]; then
  INPUT=$W/$N.input.levels.ndjson
  if [ ! -e "$INPUT" ]; then
    rm -rf $N.npair; mkdir $N.npair
    env -u MLCHECK_RELEVEL MLCHECK_STOP_UNREAD=1 MLCHECK_NEEDED=$NEED MLCHECK_NPAIR=$W/$N.npair MLCHECK_OUT=$N.npair.tsv MLCHECK_HEAP_MB=${HEAP:-9000} $SOLVER $N.npair.list > $N.npair.out 2>&1 || { echo "the pass before solving stopped:"; tail -3 $N.npair.out; exit 1; }; grep -a TOTAL $N.npair.out | cut -c1-120
    python - $N <<'Y' || exit 1
import os,sys
N=sys.argv[1]; W=os.getcwd().replace('\\','/'); ch=dict(l.rstrip('\n').split('\t') for l in open(N+'.changed',encoding='utf-8')); o=[]
for m in (l.strip() for l in open(N+'.order',encoding='utf-8')):
    for f in ('%s/%s.npair/%s.sexp'%(W,N,m),'%s/%s.npair/%s'%(W,N,os.path.basename(ch.get(m,'-'))),ch.get(m,'')):
        if os.path.isfile(f): o.append(f); break
open(N+'.input.list','w',encoding='utf-8',newline='\n').write(''.join(f+'\n' for f in o)); print(len(o),'modules changed before solving')
Y
    if [ -s $N.input.list ]; then PASS= bash "$here/levels.sh" --mode lean $N.input.list "$P" "$INPUT" || exit 1; else INPUT=; fi
  fi
fi
mkdir exp_$N; . $R/conf.sh
solver_env() { env MLCHECK_STOP_UNREAD=1 ${INPUT:+EXPOUND_LEVELS_INPUT="$INPUT"} ${M:+EXPOUND_LEVELS="$S"} MLCHECK_ERR_DEPTH=6 MLCHECK_RELEVEL=1 EXPOUND_MODE=$MODE MLCHECK_NEEDED=$NEED MLCHECK_RL_LIFT=$W/$R/lift.txt MLCHECK_RL_OUT=$W/exp_$N MLCHECK_HEAP_MB=${HEAP:-9000} MLCHECK_OUT=$N.tsv "$@"; }
REUSE=; if [ -z "$M" ]; then
  REUSE=1; export BASHEXE=$(cygpath -m "$BASH" 2>/dev/null || echo "$BASH"); rm -f $N.earlier $N.reuse.json; SOLVER=$SOLVER PASS=$PASS SAME=$SAME ALL=$ALL EARLIER=$EARLIER solver_env python "$here/reuse.py" choose $N "$P" "$INPUT" "$NEED" || exit 1
  [ ! -e $N.earlier ] || { M=$N.mods; S=$(cat $N.earlier); }
fi
date
if [ "${WORKERS:=8}" -gt 1 ]; then
  # what the modules use: reuse.py has asked for it already, unless the modules to solve were named
  [ -n "$REUSE" ] || { rm -f $N.keys.tsv; ( unset ${!MLCHECK_@}; env EXPOUND_MODE=lean ${INPUT:+EXPOUND_LEVELS="$INPUT"} EXPOUND_NEEDED=$NEED "$X" --modules "$P" $N.keys.tsv > $N.keys.log 2>&1 ) || { echo "the modules of the export could not be read, see $N.keys.log"; grep -a "^uncaught" $N.keys.log; exit 1; }; }
  [ ! -e states_$N ] || { echo "states_$N is there already: from a round that was stopped? Remove it"; exit 1; }
  solver_env WORKERS=$WORKERS SOLVER=$SOLVER KEYS=$N.keys.tsv STATES=states_$N LOG=$N.workers.txt timeout ${SECS:-20000} python "$here/parallel.py" $N.list > $N.out 2>$N.err; r=$?
else solver_env timeout ${SECS:-20000} $SOLVER $N.list > $N.out 2>$N.err; r=$?; fi; echo "solver: exit $r"; date
grep -a TOTAL $N.out | cut -c1-160; [ $r = 0 ] && grep -qa '^TOTAL' $N.out || { echo "no level file: the solver did not finish"; grep -a "cannot read\|reader failure\|^uncaught\|^fatal" $N.out | head -5; tail -2 $N.err | cut -c1-300; exit 1; }
env ${M:+EXPOUND_LEVELS="$S"} bash "$here/levels.sh" --mode $MODE $N.out.list "$P" $W/$N.levels.ndjson || exit 1
NEED=$NEED python "$here/unsolved.py" $N ${M:+"${S%.levels.ndjson}.unsolved.txt" "$M"} > $N.unsolved.msg || { echo "the unsolved declarations were not listed"; exit 1; }; head -${LISTED:-60} $N.unsolved.msg
python "$here/left.py" $N "$P" ${M:+"$S" "$M"} || exit 1
[ -z "$REUSE" ] || SOLVER=$SOLVER PASS=$PASS SAME=$SAME solver_env python "$here/reuse.py" finish $N "$P" "$INPUT" "$NEED" || [ ! -e $N.earlier ] || exit 1
F=$N
if [ -n "$MERGE" ]; then
  F=$N.merged; mkdir "$F" || exit 1
  "$MERGER" $N.out.list $F.tsv ${MERGEONLY:+-only "$MERGEONLY"} -roots "$MERGE" -one -write $W/$F > $F.log 2>&1 || { echo "merging the level parameters failed:"; tail -3 $F.log; exit 1; }
  grep '^all\|^changed' $F.log; mv $F/list $F.list; bash "$here/levels.sh" --mode $MODE $F.list "$P" $W/$F.levels.ndjson || exit 1; cp $N.left.txt $F.left.txt
fi
[ -n "$SKIPCHECK" ] && exit 0
# the check: the export with the level file, nothing else
unset ${!MLCHECK_@}
echo "$P" > $N.check.list
env EXPOUND_STOP_UNREAD=1 EXPOUND_LEVELS=$W/$F.levels.ndjson EXPOUND_MODE=$MODE EXPOUND_STAGE_NEED=$N.need EXPOUND_CUM_SAME=@${SAME:-same.txt} EXPOUND_NEEDED=$NEED EXPOUND_DECL_SECONDS=30 EXPOUND_NODE_LIMIT=40000000 EXPOUND_TEMP_LIMIT=20000000 EXPOUND_KEEP_TERMS=0 EXPOUND_HEAP_MB=${CHECKHEAP:-14000} $CHECKSET EXPOUND_OUT=$N.check.tsv "$X" $N.check.list > $N.check.out 2>&1; r=$?; echo "check: exit $r"; [ $r = 0 ] && grep -qa "^TOTAL" $N.check.out || { echo "the check did not finish"; grep -a "cannot read\|reader failure\|^uncaught\|^fatal" $N.check.out | head -5; exit 1; }
grep -a TOTAL $N.check.out | cut -c1-160; k=$(grep -a '^TOTAL' $N.check.out | sed -n 's/.*at the heap limit: \([0-9]*\).*/\1/p'); [ "${k:-0}" = 0 ] || echo "$k declarations were not checked for lack of memory: a larger CHECKHEAP"; echo "failing by themselves:"; grep "^[FT]" $N.check.tsv | grep -v "unknown constant" | cut -f1,3
head -1 $N.unsolved.msg
