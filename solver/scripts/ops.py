# ops.py LIST NEWLIST OUTDIR: the operations of the instances of Cardinal and Ordinal as constants of their own
# (Ordinal.add := Add.mk (fun x y => ..) becomes Add.mk Ordinal.add.add_op), so that they can have a theorem
# "the same value at every level", as the constants that return a cardinal have. Definitionally the same instances.
import sys,re,os
lst,new,out=sys.argv[1:]; os.makedirs(out,exist_ok=True)
DEFS={'Cardinal.instAdd','Cardinal.instMul','Cardinal.instPowCardinal','Cardinal.instLE','Ordinal.partialOrder','Ordinal.add','Ordinal.sub','Ordinal.addMonoidWithOne'}
CL={'Add.mk':'add_op','Mul.mk':'mul_op','Sub.mk':'sub_op','Pow.mk':'pow_op','LE.mk':'le_op','LT.mk':'lt_op','NatCast.mk':'natCast_op'}
L=[l.rstrip('\n') for l in open(lst)]; res=[]; found=set()
for p in L:
    if '.SetTheory.' not in p: res.append(p); continue
    s=open(p,encoding='utf-8',newline='').read()
    if not any('(def "%s"'%d in s for d in DEFS): res.append(p); continue
    lines=s.split('\n'); E={}; o=[]; ne=max(int(x) for x in re.findall(r'^\(E (\d+)',s,re.M))+1
    nl=max(int(x) for x in re.findall(r'^\(L (\d+)',s,re.M))+1; zero=None
    for l in lines:
        m=re.match(r'\(E (\d+) (.*)\)$',l)
        if m: E[int(m[1])]=m[2]
        m=re.match(r'\(def "([^"]*)" (\([^)]*\)) (\d+) (\d+)(.*)$',l)
        if not m or m[1] not in DEFS: o.append(l); continue
        found.add(m[1])
        def mk(b):
            global ne
            for k,v in E.items():
                if v==b: return k
            E[ne]=b; o.append('(E %d %s)'%(ne,b)); ne+=1; return ne-1
        def go(e):
            b=E[e]
            if not b.startswith('app '): return e
            _,f,x=b.split(); f=int(f); x=int(x)
            h,a=e,[]
            while E[h].startswith('app '): _,q,y=E[h].split(); a.append(int(y)); h=int(q)
            a=a[::-1]; c=re.match(r'const "([^"]*)" (\(.*\))$',E[h])
            if c and c[1] in CL and E[a[-1]].startswith(('lam','app')):
                T=a[0]; op=m[1]+'.'+CL[c[1]]; lv=re.match(r'const "[^"]*" (\(.*\))$',E[T])[1]
                if c[1] in('LE.mk','LT.mk'):
                    z=[k for k in re.findall(r'^\(L (\d+) zero\)',s,re.M)]
                    R=mk('sort '+z[0])
                else: R=T
                ty=mk('pi %d %d'%(mk('const "Nat" ()'),T)) if c[1]=='NatCast.mk' else mk('pi %d %d'%(T,mk('pi %d %d'%(T,R))))
                o.append('(def "%s" %s %d %d abbrev)'%(op,m[2],ty,a[-1]))
                return mk('app %d %d'%(f,mk('const "%s" %s'%(op,lv))))
            nf,nx=go(f),go(x)
            return e if (nf,nx)==(f,x) else mk('app %d %d'%(nf,nx))
        v=go(int(m[4])); assert v!=int(m[4]),m[1]
        o.append('(def "%s" %s %s %d%s'%(m[1],m[2],m[3],v,m[5]))
    q=out+'/'+p.rsplit('/',1)[1]; open(q,'w',encoding='utf-8',newline='').write('\n'.join(o)); res.append(os.getcwd().replace('\\','/')+'/'+q)
assert found==DEFS,DEFS-found
open(new,'w',newline='\n').write('\n'.join(res)+'\n')
