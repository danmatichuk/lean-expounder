import re,glob,collections,sys
cnt=collections.Counter(); ex={}
for fn in sorted(glob.glob('exp3/*.sexp')):
    s=open(fn,encoding='utf-8').read()
    if 'ImplAux.DPair' not in s: continue
    E={}
    for m in re.finditer(r'^\(E (\d+) (.*)\)$',s,re.M): E[int(m[1])]=m[2]
    for i,e in E.items():
        if e.startswith('app '):
            a,b=map(int,e.split()[1:]); h=E[a]
            if h.startswith('const "ImplAux.DPair'):
                n=h.split('"')[1]; A=E[b].split('(')[0]; A=A if A.startswith('const') else A.split()[0]
                k=(n,A); cnt[k]+=1; ex.setdefault(k,fn)
for k,v in cnt.most_common(40): print(v,k,ex[k])
