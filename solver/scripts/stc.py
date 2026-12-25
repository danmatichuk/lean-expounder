# stc.py TAG LIST SECS [VAR=..]: st.sh over a long list, in processes that stop at a heap size (STOP MB, default 12000) and are
# followed by another one with the modules before it trusted. TAG.tsv, TAG.out and the need file (MLCHECK_STAGE_NEED) are of all parts together
import sys,os,re,subprocess
T,L,S=sys.argv[1:4]; V=dict(x.split('=',1) for x in sys.argv[4:]); need=V.pop('MLCHECK_STAGE_NEED',None)
src=open('../CIC/mlcheck/stage_merge.py',encoding='utf-8').read(); off={'L':0,'E':0}   # its reader of export lines
exec('import re\n'+src[src.index('D = re.compile'):src.index('groups = []')])
def text(p,num):
    s=''
    for x in p:
        t=x if isinstance(x,str) else num(x); s+=(' ' if s and s[-1] not in ' (' and t!=')' else '')+t
    return s
ms=[l.strip() for l in open(L,encoding='utf-8') if l.strip()]; at=k=0; tsv=[]; out=[]; nd=[]; tot=[0]*4; stop=int(os.environ.get('STOP','12000')); seen=set()
while at<len(ms):
    t='%s_p%d'%(T,k); open(t+'.list','w',encoding='utf-8',newline='\n').writelines(('trusted ' if i<at else '')+m+'\n' for i,m in enumerate(ms))
    a=['%s=%s'%x for x in {**V,'MLCHECK_HEAP_STOP_MB':str(stop),'MLCHECK_HEAP_MB':str(stop+6000)}.items()]+(['MLCHECK_STAGE_NEED=%s.need'%t] if need else [])
    if not os.environ.get('JOIN'): subprocess.run([os.environ.get('GITBASH','C:/Program Files/Git/usr/bin/bash.exe'),'st.sh',t,t+'.list',S]+a,stdout=subprocess.DEVNULL)
    o=open(t+'.out',encoding='utf-8',errors='replace').read(); m=re.search(r'^stopping before (.*): heap',o,re.M); q=re.search(r'^TOTAL: \d+ modules; (\d+) ok, (\d+) fail, (\d+) timeout, (\d+) trusted.*',o,re.M)
    if not q: print('part',k,'did not finish'); sys.exit(1)
    nxt=ms.index(m[1]) if m else len(ms); hl=re.search(r'at the heap limit: (\d+)',q[0])
    print('part %d: modules %d to %d; %s; heap limit %s'%(k,at,nxt-1,q[0][:120],hl and hl[1]),flush=True)
    if nxt<=at: print('no room'); sys.exit(1)
    out.append(o); tsv.append(open(t+'.tsv',encoding='utf-8',errors='replace').read())
    if need:   # the parts' files number levels and terms from 0 each: moved up; a theorem that an earlier part asked for is left out
        nl=ne=0; aft=None; own=[]   # own: a theorem's levels and terms, after its (after ..) line
        for l in open(t+'.need',encoding='utf-8'):
            l=l.rstrip('\n')
            if l.startswith('(after '): aft=l; continue
            kind,n,p=refs(l); num=lambda x: str(x[1]+off[x[0]])
            if kind=='D':
                if p[0] not in seen: seen.add(p[0]); nd+=[aft]+own+[text(p,num)+')']; own=[]
                continue
            if kind=='L': nl=max(nl,n+1)
            else: ne=max(ne,n+1)
            own.append('(%s %d %s)'%(kind,n+off[kind],text(p,num).rstrip()))
        off={'L':off['L']+nl,'E':off['E']+ne}
    at=nxt; k+=1
R=''.join(tsv); open(T+'.tsv','w',encoding='utf-8',newline='\n').write(R); open(T+'.out','w',encoding='utf-8',newline='\n').write(''.join(out))
if need: open(need,'w',encoding='utf-8',newline='\n').write(''.join(x+'\n' for x in nd)); print(len(seen),'level theorems wanted')
F=[l.split('\t') for l in R.split('\n') if l[:2] in('F\t','T\t')]; r=[f for f in F if f[0]=='F' and 'unknown constant' not in f[-1]]
print('ALL PARTS: %d fail, %d of them by themselves, %d timeouts'%(sum(f[0]=='F' for f in F),len(r),sum(f[0]=='T' for f in F)))
