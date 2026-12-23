# ctorneed.py LIST DEPS NEED NEWDEPS NEWNEED: constructors go with their types, with what their own types name
import sys,re
L,D,N,D2,N2=sys.argv[1:]
c={}
for p in open(L,encoding='utf-8').read().split():
    for l in open(p,encoding='utf-8'):
        if l.startswith('(ctor '):
            m=re.match(r'\(ctor "([^"]*)" \([^)]*\) \d+ "([^"]*)"',l)
            if m: c.setdefault(m[2],[]).append(m[1])
dep={}; out=[]
for l in open(D,encoding='utf-8'):
    f=l.rstrip('\n').split('\t'); 
    if f[1] in c:
        new=[x for x in c[f[1]] if x not in f[2:]]; f=f[:2]+f[2:]+new if len(f)!=3 or ' ' not in f[2] else f[:2]+[' '.join([f[2]]+new)]
    dep[f[1]]=f; out.append('\t'.join(f))
open(D2,'w',encoding='utf-8',newline='\n').write('\n'.join(out)+'\n')
need=[x for x in open(N,encoding='utf-8').read().split('\n') if x]; s=set(need); st=[y for x in need for y in c.get(x,())]; add=[]
while st:
    x=st.pop()
    if x in s: continue
    s.add(x); add.append(x)
    if x in dep: st+=[y for y in (dep[x][2].split(' ') if len(dep[x])==3 else dep[x][2:]) if y]
    st+=c.get(x,[])
open(N2,'w',encoding='utf-8',newline='\n').write('\n'.join(need+add)+'\n'); print(len(need),'+',len(add),add[:12])
