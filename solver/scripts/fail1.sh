# fail1.sh RUN DEPTH MODULE..: mlcheck on these modules only, everything else trusted; heap at most 3.4 GB
R=$1; DP=$2; shift 2
PYTHONUTF8=1 python - $R "$@" <<'P'
import sys
R=sys.argv[1]; M=sys.argv[2:]; O=[]; last=0
for l in open(R+'q.list',encoding='utf8'):
    l=l.strip(); p=l.split(' ')[-1]; b=p.split('/')[-1][:-5]
    hit=any(b==m or b==m+'.impl' for m in M); O.append(p if hit else 'trusted '+p)
    if hit: last=len(O)
open('f1.list','w',encoding='utf8',newline='\n').write('\n'.join(O[:last])+'\n'); print(last)
P
nice -n 19 bash st.sh f1 f1.list 400 MLCHECK_KEEP_TERMS=0 MLCHECK_STAGE_NEED=f1.need MLCHECK_ERR_DEPTH=$DP MLCHECK_HEAP_MB=3400 > f1.log 2>&1
grep -a TOTAL f1.out | cut -c1-150; grep -aoh "heap [0-9]* MB" f1.out | sort -k2 -n | tail -1
grep "^[FT]" f1.tsv | grep -v "unknown constant" | cut -f3,5 | sed 's/OAI.NumberTheory.ExtendedRiemannHypothesis/E/g; s/OAI.NumberTheory.Transcendence/T/g; s/((0+1)+1)/2/g; s/(0+1)/1/g'
