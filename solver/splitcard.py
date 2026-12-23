# splitcard.py LIST OUTDIR NEWLIST: the module of Cardinal in two, the first up to Cardinal with Cardinal.mk and what
# the Isabelle proof of its theorem at two levels takes (stage_cardinal.py about_mk)
import sys,os,re
L,O,N=sys.argv[1:]; out=[]; os.makedirs(O,exist_ok=True)
D=re.compile(r'^\((def|thm|opaque|axiom|ind|ctor|size) "([^"]*)"')
X={'Cardinal','Cardinal.mk','Cardinal._quot','Cardinal.mk._quot','Cardinal.isEquivalent._stage2','Cardinal.isEquivalent._symm','Cardinal.isEquivalent._trans'}
for p in open(L,encoding='utf-8').read().split():
    b=os.path.basename(p)
    if not b.startswith('Mathlib.SetTheory.Cardinal.Defs.'): out.append(p); continue
    ls=open(p,encoding='utf-8',newline='').read().splitlines(True); k=next((i for i,l in enumerate(ls) if l.startswith('(def "Cardinal" ')),None)
    if k is None or not any(l.startswith('(thm "Cardinal._quot"') for l in ls): out.append(p); continue
    first=lambda i,l:(m:=D.match(l)) and (i<k or m[2] in X)
    e=max(i for i,l in enumerate(ls) if (m:=D.match(l)) and m[2] in X)
    A=[l for i,l in enumerate(ls) if i<=e and (not D.match(l) or first(i,l))]+[')\n']; B=[l for i,l in enumerate(ls) if not first(i,l)]
    for n,t in ((b.replace('.Defs.','.Defs.Quot.'),A),(b,B)):
        open(O+'/'+n,'w',encoding='utf-8',newline='').write(''.join(t)); out.append(O+'/'+n)
open(N,'w',encoding='utf-8',newline='\n').write('\n'.join(out)+'\n'); print(len(out),'modules')
