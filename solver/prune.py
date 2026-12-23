# prune.py LIST NEED: LIST without the modules that hold nothing of NEED (the last one stays)
import sys,re
need=set(open(sys.argv[2],encoding='utf-8').read().split('\n')); M=set()
for l in open('deps_e5.tsv',encoding='utf-8'):
    f=l.split('\t',2)
    if f[1].rstrip('\n') in need: M.add(f[0])
L=open(sys.argv[1],encoding='utf-8').read().split()
N={re.sub(r'\.impl$','',m) for m in M}
r=[p for i,p in enumerate(L) if i==len(L)-1 or re.sub(r'(\.impl)?\.sexp$','',p.split('/')[-1]) in N or 'ImplAux' in p or 'EvalEqs' in p or 'Impl' in p.split('/')[-1]]
open(sys.argv[1],'w',encoding='utf-8',newline='\n').write('\n'.join(r)+'\n'); print(len(L),'->',len(r),'modules')
