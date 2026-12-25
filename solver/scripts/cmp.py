# cmp.py BASE TAG..: own.py on several rounds, what changes against BASE
import sys,own
from own import sh
A={t:own.main(t) for t in sys.argv[1:]}; b=sys.argv[1]
def errs(t):
    return {f[2] for q in('','q') for f in (l.rstrip('\n').split('\t') for l in open(t+q+'.tsv',encoding='utf8',errors='replace')) if f[0] in 'FT' and not (len(f)>4 and 'unknown constant' in f[4])}
for t,(no,ow) in A.items():
    e=errs(t); print('==',t,len(no),'not accepted;',len(ow),'with accepted dependencies only;',len(e),'own errors;',len(ow|e),'together'); 
    if t!=b:
        n0,o0=A[b]; print('   not accepted: +%d -%d'%(len(no-n0),len(n0-no)));
        x0=o0|errs(b); x=ow|e
        print('   new:',' '.join(sh(n) for n in sorted(x-x0-(x&n0)))); print('   were hidden:',' '.join(sh(n) for n in sorted((x-x0)&n0)))
