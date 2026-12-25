# modcone.py DEPS LIST OUT MODULE: the modules of LIST that MODULE's declarations reach
import sys
dep,lst,out,mod=sys.argv[1:]
D={};M={};r=[]
for l in open(dep,encoding='utf-8'):
    f=l.rstrip('\n').split('\t');D[f[1]]=f[3:];M[f[1]]=f[0]
    if f[0] in(mod,mod+'.impl'): r.append(f[1])
P=set(r);st=list(r)
while st:
    for x in D.get(st.pop(),()):
        if x not in P:P.add(x);st.append(x)
ms={M[x] for x in P if x in M}
import os
b=lambda p:os.path.basename(p.strip())[:-5]
s=lambda m:m[:-5] if m.endswith('.impl') else m
ms={s(m) for m in ms}
L=[l for l in open(lst,encoding='utf-8') if s(b(l)) in ms or s(b(l)).startswith('Init.')]
open(out,'w',encoding='utf-8',newline='\n').writelines(L);print(len(L))
