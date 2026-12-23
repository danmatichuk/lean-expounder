# reach2.py DEPS.tsv OUT NAME..: what every declaration of Bridge.GRHPort reaches; is NAME reached, and by whom
import sys,collections
sys.stdout.reconfigure(encoding='utf-8')
D={}; R=[]
for l in open(sys.argv[1],encoding='utf-8'):
    f=l.rstrip('\n').split('\t'); D[f[1]]=f[3:]
    if f[0].startswith('Bridge.GRHPort'): R.append(f[1])
R=[n for a in sys.argv[3:] for n in (open(a[1:],encoding='utf-8').read().split() if a[0]=='@' else [a])]
P=set(R); st=list(R)
while st:
    for x in D.get(st.pop(),()):
        if x not in P: P.add(x); st.append(x)
open(sys.argv[2],'w',encoding='utf-8',newline='\n').write('\n'.join(sorted(P))+'\n'); print(len(R),'roots',len(P),'reached',len(D))
