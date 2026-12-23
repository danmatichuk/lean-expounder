# the failing comparisons before the FAIL line: an indented tree of the last top-level failing one
import re,sys
L=open(sys.argv[1],encoding='utf-8',errors='replace').read().split('\n'); W=int(sys.argv[2]); MD=int(sys.argv[3])
txt={}; res=[]
for l in L:
    if l.startswith('DEFEQ '):
        p=l.split(' ',3); txt[(p[1],p[2])]=p[3]
    elif l.startswith('RES '):
        _,d,a,b,r=l.split(); res.append((int(d),a,b,r))
    elif ': FAIL' in l: break
last=max(i for i,x in enumerate(res) if x[0]==0 and x[3]=='0')
prev=max([i for i in range(last) if res[i][0]==0]+[-1])
seg=res[prev+1:last+1][::-1]
def sh(s):
    s=re.sub(r'_private\.\S*?\.0\.','',s).replace('OAI.NumberTheory.ExtendedRiemannHypothesis','E'); return re.sub(r'\.\{[^}]*\}','',s) if len(sys.argv)<5 else s
# reversed post-order = parent first, children in reverse; follow failing ones
for d,a,b,r in seg:
    if r=='0' and d<=MD:
        x,y=(txt.get((a,b),'? == ?').split('  ==  ')+['?'])[:2]
        print(' '*d+f'[{d}]',sh(x).strip()[:W],'\n'+' '*d+'   ==',sh(y).strip()[:W])
