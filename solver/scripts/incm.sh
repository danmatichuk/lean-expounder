# incm.sh TAG [N]: mlcheck on the exports of inc.sh's run TAG, what came before it trusted (exp_gy); failures by themselves
T=$1; [ -e ${T}x.list ] || grep -v "^given" ${GL:-giw.list} > ${T}x.list; python - $T <<'P'
import sys,os
T=sys.argv[1]; L=[l.strip() for l in open('er13.list',encoding='utf8') if l.strip()]; B=[os.path.basename(l) for l in L]
S=[os.path.basename(l.strip()) for l in open(T+'x.list',encoding='utf8')] if os.path.exists(T+'x.list') else [b for b in B if os.path.exists('exp_%s/%s'%(T,b))]
S=set(S); m=max(i for i,b in enumerate(B) if b in S)
# modules that the run took as given: trusted
open(T+'q.list','w',encoding='utf8',newline='\n').write(''.join(('exp_%s/%s\n'%(T,b) if b in S else 'trusted exp_gy/%s\n'%b) for b in B[:m+1]))
P
nice -n 19 bash st.sh ${T}q ${T}q.list ${SECS:-500} MLCHECK_KEEP_TERMS=0 MLCHECK_STAGE_NEED=${T}q.need MLCHECK_ERR_DEPTH=${D:-7} > ${T}q.log 2>&1
grep -a TOTAL ${T}q.out | cut -c1-140; grep "^[FT]" ${T}q.tsv | grep -v "unknown constant" | cut -f1,3,5 | sed 's/OAI.NumberTheory.ExtendedRiemannHypothesis/E/g; s/OAI.NumberTheory.Transcendence/T/g' | cut -c1-${W:-420} | head -${N:-30}
