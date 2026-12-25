# cone2.py LIST DEPS.tsv: for every declaration of the modules of LIST the constants it names (module, name, kind, constants)
import re,sys,os
from multiprocessing import Pool
N=r'("(?:[^"\\]|\\.)*"|\(u [^)]*\))'
def nm(s): return s[1:-1] if s[0]=='"' else bytes(int(x) for x in s[3:-1].split()).decode()
EL=re.compile(r'\(E (\d+) (\w+) (.*)\)$'); CN=re.compile(N); DL=re.compile(r'\((def|thm|opaque|axiom|ind|ctor|rec|quot) '+N+r' \((?:[^()]|\([^)]*\))*\) (.*)\)$')
def one(p):
    E={}; out=[]; m0=os.path.basename(p)[:-5]
    for l in open(p,encoding='utf-8'):
        l=l.rstrip('\r\n'); m=EL.match(l)
        if m:
            k,r=m[2],m[3]
            if k=='const': E[int(m[1])]=(nm(CN.match(r)[1]),())
            elif k in('app','lam','pi','let','mdata'): E[int(m[1])]=(None,tuple(int(x) for x in re.findall(r'\d+',r)))
            elif k=='proj': q=CN.match(r); E[int(m[1])]=(nm(q[1]),(int(r[q.end():].split()[1]),))
            continue
        m=DL.match(l)
        if not m: continue
        k=m[1]; r=re.sub(N,' ',m[3]) if k in('def','thm','opaque','axiom') else m[3]
        ids=[int(x) for x in re.findall(r'\d+',r)[:2 if k in('def','thm','opaque') else 1]]
        S=set(nm(x) for x in CN.findall(m[3])) if k in('ind','ctor','rec') else set(); seen=set(); st=ids[:]
        if k=='rec':  # its rules: every number that is an expression, over-approximated by the type
            pass
        while st:
            e=st.pop()
            if e in seen: continue
            seen.add(e); c,a=E.get(e,(None,()))
            if c: S.add(c)
            st.extend(a)
        n=nm(m[2]); S.discard(n); out.append('\t'.join([m0,n,k]+sorted(S)))
    return out
if __name__=='__main__':
    L=open(sys.argv[1]).read().split()
    with Pool(10) as pool, open(sys.argv[2],'w',encoding='utf-8',newline='\n') as f:
        for o in pool.imap(one,L,chunksize=8):
            if o: f.write('\n'.join(o)+'\n')
