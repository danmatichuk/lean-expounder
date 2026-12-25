# given.py LIST FROM SOLVED OUT NEED [DEPS]: the modules of LIST before number FROM as "given" ones for the solver: what the modules
# from FROM on need of them (types, and values of definitions), Lean's levels (LIST's files) and the solved heights (SOLVED/) paired.
# NEED: the needed names (those from FROM on count). Writes OUT/<module>.sexp and OUT.list ("given ..." lines, then LIST from FROM on).
import sys,os,re,threading
sys.setrecursionlimit(1000000); threading.stack_size(200<<20)
D=re.compile(r'^\((axiom|def|thm|opaque|ind|ctor|rec|quot) "([^"]*)" \(([^)]*)\) (\d+)(.*)\)$')
U=re.compile(r'\(u((?: \d+)+)\)')
def read(p):
    E={};L={};R=[]
    with open(p,encoding='utf8') as f:
        for l in f:
            if '(u ' in l: l=U.sub(lambda m:'"'+bytes(int(x) for x in m[1].split()).decode('utf8')+'"',l)
            c=l[1:3]
            if c=='E ': i,r=l[3:-2].split(' ',1); E[int(i)]=r
            elif c=='L ': i,r=l[3:-2].split(' ',1); L[int(i)]=r
            elif l[1:6]!='size ' and l[0]=='(' and len(l)>3:
                m=D.match(l.rstrip('\n'))
                if m: R.append(m.groups())
    return E,L,R
def const(r):
    n,q=r[6:].rsplit('(',1); return n.strip()[1:-1],[int(x) for x in q[:-1].split()]
def main():
    LIST,k,S,O,N=sys.argv[1:6]; k,*ch=k.split(','); k=int(k); DEPS=sys.argv[6] if len(sys.argv)>6 else 'deps_e12.tsv'
    P=[l.strip() for l in open(LIST,encoding='utf8') if l.strip()]; B=[os.path.basename(p) for p in P]; at={b[:-5]:i for i,b in enumerate(B)}
    want=set(open(N,encoding='utf8').read().split('\n')); mod={}; need=set(x.strip() for x in open('im.txt',encoding='utf8') if x.strip()); by={}
    for l in open(DEPS,encoding='utf8'):
        f=l.rstrip('\n').split('\t'); i=at.get(f[0],-1); mod.setdefault(f[1],i)
        if i>=k and (f[2] in('ind','ctor','rec') or f[1] in want): need.update(f[3:]); need.add(f[1])
    # FROM: <number>,<name>..: also the modules before it with something that rests on one of these names
    solve=set(range(k,len(P)))
    if ch:
        rev={}; dl=[l.rstrip('\n').split('\t') for l in open(DEPS,encoding='utf8')]
        for f in dl:
            if f[2] in('ind','ctor','rec') or f[1] in want:
                for x in f[3:]: rev.setdefault(x,[]).append(f[1])
        st=list(ch); seen=set(st)
        while st:
            for y in rev.get(st.pop(),()):
                if y not in seen: seen.add(y); st.append(y)
        solve|={mod[n] for n in seen if mod.get(n,-1)>=0}; print(len(seen),'names rest on',ch,';',sum(i<k for i in solve),'modules before',k)
        for f in dl:
            if at.get(f[0],-1) in solve and (f[2] in('ind','ctor','rec') or f[1] in want): need.update(f[3:]); need.add(f[1])
    for n in need: by.setdefault(mod.get(n,-1),set()).add(n)
    iota={}
    for n,i in mod.items():
        if n.startswith(('ImplAux.Iota.','ImplAux.NatOp.')) and 0<=i<k: iota.setdefault(i,[]).append(n)
    def want1(n):
        if n not in need: need.add(n); by.setdefault(mod.get(n,-1),set()).add(n)
    os.makedirs(O,exist_ok=True); out={}; bad=0; cnt=0
    for i in range(k-1,-1,-1):
        if i in solve or not by.get(i) and i not in iota: continue
        if not any(n in need for n in by.get(i,())) and not iota.get(i): continue
        So=read(P[i]); Ss=read(S+'/'+B[i]); Ro={r[1]:r for r in So[2]}; Eo,Lo=So[0],So[1]; Es,Ls=Ss[0],Ss[1]
        lines=[]; nl=ne=0; lvm={}; lm={}; ze={}
        def lcopy(T,j,tag):
            nonlocal nl
            q=(tag,j)
            if q in lvm: return lvm[q]
            p=T[j].split(' ')
            if p[0] in('succ','max','imax'): s=p[0]+' '+' '.join(str(lcopy(T,int(x),tag)) for x in p[1:])
            else: s=T[j]
            if s in lm: lvm[q]=lm[s]; return lm[s]
            lines.append('(L %d %s)'%(nl,s)); lm[s]=lvm[q]=nl; nl+=1; return nl-1
        def dual(a,b):
            nonlocal nl
            x=lcopy(Lo,a,0) if a is not None else zero(); y=lcopy(Ls,b,1)
            s='dual %d %d'%(x,y)
            if s not in lm: lines.append('(L %d %s)'%(nl,s)); lm[s]=nl; nl+=1
            return lm[s]
        def zero():
            nonlocal nl
            if 'zero' not in lm: lines.append('(L %d zero)'%nl); lm['zero']=nl; nl+=1
            return lm['zero']
        def zp(a,b):
            nonlocal ne
            if (a,b) in ze: return ze[a,b]
            x,y=Eo[a],Es[b]; kd=y.split(' ',1)[0]
            if x.split(' ',1)[0]!=kd: raise ValueError('%s / %s'%(x[:80],y[:80]))
            if kd in('app','lam','pi'):
                a1,a2=x.split(' ')[1:3]; b1,b2=y.split(' ')[1:3]; s='%s %d %d'%(kd,zp(int(a1),int(b1)),zp(int(a2),int(b2)))
            elif kd=='const':
                n,us=const(x); m,hs=const(y)
                if n!=m or len(us)>len(hs): raise ValueError('%s / %s'%(x[:80],y[:80]))
                want1(n); s='const "%s" (%s)'%(n,' '.join(str(dual(us[q] if q<len(us) else None,hs[q])) for q in range(len(hs))))
            elif kd=='sort': s='sort %d'%dual(int(x[5:]),int(y[5:]))
            elif kd=='let': X=[int(q) for q in x.split(' ')[1:4]]; Y=[int(q) for q in y.split(' ')[1:4]]; s='let %d %d %d 0'%tuple(zp(p,q) for p,q in zip(X,Y))
            elif kd=='proj':
                m=re.match(r'proj "([^"]*)" (\d+) (\d+)$',x); m2=re.match(r'proj "([^"]*)" (\d+) (\d+)$',y)
                if m.groups()[:2]!=m2.groups()[:2]: raise ValueError('proj')
                want1(m[1]); s='proj "%s" %s %d'%(m[1],m[2],zp(int(m[3]),int(m2[3])))
            else:
                if x!=y: raise ValueError('%s / %s'%(x[:80],y[:80]))
                s=x
            lines.append('(E %d %s)'%(ne,s)); ze[a,b]=ne; ne+=1; return ne-1
        # groups of inductive types: all or nothing
        grp=[]; g=None; pk=None
        for r in Ss[2]:
            if r[0]=='ind' and pk!='ind': g=[]; grp.append(g)
            if r[0] in('ind','ctor','rec'): (g if g is not None else grp.append([]) or grp[-1]).append(r)
            pk=r[0]
        done={}; own={}
        for g in grp:
            for r in g: own[r[1]]=g
        while True:
            todo=[r for r in Ss[2] if r[1] not in done and (r[1] in need or (r[1] in own and any(q[1] in need for q in own[r[1]])) or r[1].startswith('ImplAux.NatOp.') or r[1].startswith('ImplAux.Iota.'))]
            if not todo: break
            for r in todo:
                kd,n,lp,t,rest=r; o=Ro.get(n)
                if o is None: done[n]=None; bad+=1; print('not in the input:',n); continue
                try:
                    ty=zp(int(o[3]),int(t))
                    if kd=='def':
                        v,h=rest.split(' ')[1:3]; vo=o[4].split(' ')[1]; rs=' %d %s'%(zp(int(vo),int(v)),h)
                    elif kd in('thm','opaque'): rs=' 0'
                    elif kd=='rec':
                        i1=rest.index('('); A=re.findall(r'\("([^"]*)" (\d+) (\d+)\)',rest[i1:]); Bq=re.findall(r'\("([^"]*)" (\d+) (\d+)\)',o[4][o[4].index('('):])
                        rs=rest[:i1]+'('+' '.join('("%s" %s %d)'%(x[0],x[1],zp(int(y[2]),int(x[2]))) for x,y in zip(A,Bq))+')'
                    else: rs=rest
                    done[n]='(%s "%s" (%s) %d%s)'%(kd,n,lp,ty,rs); cnt+=1
                except (ValueError,KeyError) as e: done[n]=None; bad+=1; print('differs:',B[i],n,e)
        ds=[done[r[1]] for r in Ss[2] if done.get(r[1])]
        have={r[1] for r in Ss[2]}
        for n in by.get(i,()):
            if n not in have: print('not solved:',B[i],n); bad+=1
        if ds:
            with open(O+'/'+B[i],'w',encoding='utf8',newline='\n') as f: f.write('(\n'+'\n'.join(lines)+'\n'+'\n'.join(ds)+'\n)\n')
            out[i]=1
        if i%200==0: print(i,cnt,bad,flush=True)
    with open(O+'.list','w',encoding='utf8',newline='\n') as f:
        for i in range(len(P)):
            if i in solve: f.write(P[i]+'\n')
            elif i in out: f.write('given %s/%s\n'%(O,B[i]))
    print(cnt,'declarations given,',bad,'left out;',len(out),'modules'); print('no module:',[n for n in by.get(-1,())][:10])
t=threading.Thread(target=main); t.start(); t.join()
