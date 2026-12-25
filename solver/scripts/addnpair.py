# addnpair.py FILE: the declarations of ImplAux.NPair put after ImplAux.DPair.rec
import re,sys
p=sys.argv[1]; s=open(p,encoding='utf-8').read()
if '(ind "ImplAux.NPair"' in s: raise SystemExit('there already')
ne=max(int(x) for x in re.findall(r'^\(E (\d+)',s,re.M))+1; nl=max(int(x) for x in re.findall(r'^\(L (\d+)',s,re.M))+1
T=[]
for NP,NT in(('ImplAux.NPair','Nat'),('ImplAux.BPair','Bool')):
    out=[]; em={}; lm={}
    def L(t):
        global nl
        if t in lm: return lm[t]
        a=' '.join([t[0]]+[str(L(x)) if isinstance(x,tuple) else '"%s"'%x for x in t[1:]])
        lm[t]=nl; out.append('(L %d %s)'.replace('ImplAux.NPair',NP)%(nl,a)); nl+=1; return lm[t]
    def E(k,*a):
        global ne
        if k=='const': b='"%s" (%s)'%(a[0],' '.join(str(L(x)) for x in a[1:]))
        elif k=='sort': b=str(L(a[0]))
        elif k=='proj': b='"%s" %d %d'%a
        else: b=' '.join(map(str,a))
        b=k+' '+b
        if b in em: return em[b]
        em[b]=ne; out.append('(E %d %s)'.replace('ImplAux.NPair',NP)%(ne,b)); ne+=1; return em[b]
    def app(f,*a):
        for x in a: f=E('app',f,x)
        return f
    def tele(k,ds,b):
        for d in reversed(ds): b=E(k,d,b)
        return b
    v=('param','v'); u=('param','u_1'); one=('succ',('zero',)); N=E('const',NT); V=lambda i:E('bvar',i)
    B=E('pi',N,E('sort',v)); P=lambda b:app(E('const',NP,v),b); mk=lambda *a:app(E('const',NP+'.mk',v),*a)
    def d(s): out.append(s)
    d('(ind "ImplAux.NPair" ("v") %d 1 0 ("ImplAux.NPair.mk") 0)'.replace('ImplAux.NPair',NP)%E('pi',B,E('sort',('max',one,v))))
    d('(ctor "ImplAux.NPair.mk" ("v") %d "ImplAux.NPair" 1 2)'.replace('ImplAux.NPair',NP)%tele('pi',[B,N,app(V(1),V(0))],P(V(2))))
    M=E('pi',P(V(0)),E('sort',u)); m=tele('pi',[N,app(V(2),V(0))],app(V(2),mk(V(3),V(1),V(0))))
    rhs=tele('lam',[B,M,m,N,app(V(3),V(0))],app(V(2),V(1),V(0)))
    d('(rec "ImplAux.NPair.rec" ("u_1" "v") %d 1 0 1 1 0 (("ImplAux.NPair.mk" 2 %d)))'.replace('ImplAux.NPair',NP)%(tele('pi',[B,M,m,P(V(2))],app(V(2),V(0))),rhs))
    pr=lambda i:E('proj',NP,i,V(0))
    d('(def "ImplAux.NPair.fst" ("v") %d %d abbrev)'.replace('ImplAux.NPair',NP)%(tele('pi',[B,P(V(0))],N),tele('lam',[B,P(V(0))],pr(0))))
    d('(def "ImplAux.NPair.snd" ("v") %d %d abbrev)'.replace('ImplAux.NPair',NP)%(tele('pi',[B,P(V(0))],app(V(1),pr(0))),tele('lam',[B,P(V(0))],pr(1))))

    T+=out
i=max(s.index('(rec "ImplAux.DPair.rec"'),max(m.start() for m in re.finditer(r'^\((ctor|rec) "Bool\.',s,re.M))); i=s.index('\n',i)+1
open(p,'w',encoding='utf-8',newline='\n').write(s[:i]+'\n'.join(T)+'\n'+s[i:])
