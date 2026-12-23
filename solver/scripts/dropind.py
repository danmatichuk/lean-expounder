# dropind.py LIST OUTDIR NEWLIST: the exports without the types whose constructor is not in any of them (nothing that is
# needed uses them), and without what names one of those
import sys,os,re
L,O,N2=sys.argv[1:]; os.makedirs(O,exist_ok=True); out=[]; ks=[]; T={}; ct=set(); gone=set()
for p in open(L,encoding='utf-8').read().split():
    T[p]=open(p,encoding='utf-8',newline='').read(); ct|=set(re.findall(r'^\(ctor "([^"]*)"',T[p],re.M))
R=re.compile(r'\((ind|ctor|def|thm|axiom|opaque|size) "([^"]*)" (?:\([^)]*\))?(.*)')
for p,t in T.items():
    q=O+'/'+p.split('/')[-1]; r=[]; bad=set()
    for l in t.splitlines(True):
        if l.startswith('(E '):
            if gone:
                f=l.rstrip(')\r\n').split(' ',3)
                if '"' in l and (m:=re.search(r'"([^"]*)"',l)) and f[2]!='lit' and m[1] in gone: bad.add(f[1])
                if bad and f[2] in ('app','pi','lam','let','proj') and any(x in bad for x in re.sub(r'"[^"]*"','',f[3]).split()): bad.add(f[1])
        else:
            m=R.match(l)
            if m:
                k,n,s=m.groups()
                if k=='size':
                    if n in gone: continue
                else:
                    ids=re.sub(r'"[^"]*"','',s).replace(')',' ').split()
                    if (k=='ind' and any(x not in ct for x in re.findall(r'"([^"]*)"',s))) or (k=='ctor' and re.findall(r'"([^"]*)"',s)[0] in gone) or any(x in bad for x in ids[:1 if k in('ind','ctor','axiom') else 2]):
                        gone.add(n); ks.append(n); continue
        r.append(l)
    open(q,'w',encoding='utf-8',newline='').write(''.join(r)); out.append(q)
open(N2,'w',encoding='utf-8',newline='\n').write('\n'.join(out)+'\n'); print(len(ks),'left out',ks[:40])
