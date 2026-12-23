# leaf.py OUT WIDTH: comparisons that fail without a failing comparison inside, in the last failing top-level one
import re,sys
L=open(sys.argv[1],encoding='utf-8',errors='replace').read().split('\n'); W=int(sys.argv[2])
txt={}; res=[]
for l in L:
    if l.startswith('DEFEQ '): p=l.split(' ',3); txt[(p[1],p[2])]=p[3]
    elif l.startswith('RES '): _,d,a,b,r=l.split(); res.append((int(d),a,b,r))
    elif ': FAIL' in l: break
last=max(i for i,x in enumerate(res) if x[0]==0 and x[3]=='0')
prev=max([i for i in range(last) if res[i][0]==0]+[-1])
seg=res[prev+1:last+1]; seen={}
for i,(d,a,b,r) in enumerate(seg):
    if r!='0': continue
    j=i-1; bad=False
    while j>=0 and seg[j][0]>d:
        if seg[j][3]=='0': bad=True
        j-=1
    if not bad: seen[(a,b)]=(d,seen.get((a,b),(0,0))[1]+1)
def sh(s): return re.sub(r'_private\.\S*?\.0\.','',s).replace('OAI.NumberTheory.ExtendedRiemannHypothesis','E').replace('((0+1)+1)','2').replace('(0+1)','1')
for (a,b),(d,n) in list(seen.items())[:int(sys.argv[3]) if len(sys.argv)>3 else 999]:
    x,y=(txt.get((a,b),'?')+'  ==  ').split('  ==  ')[:2]; print(f'[{d}] x{n}',sh(x).strip()[:W],'\n     ==',sh(y).strip()[:W])
