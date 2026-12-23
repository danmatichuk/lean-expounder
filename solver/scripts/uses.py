"""uses.py EXPDIR LIST NAME REGEX: constants that NAME's declaration (in LIST's exports) mentions, whose relevelled statement in EXPDIR has a match of REGEX"""
import sys,re,os,glob
d,lst,name,rx=sys.argv[1:]; rx=re.compile(rx)
sys.path.insert(0,'.')
D=re.compile(r'^\((def|thm|ctor|opaque|axiom|ind) ("(?:[^"\\]|\\.)*") \(([^)]*)\) (\d+)(?: (\d+))?')
def parse(p):
    L={};E={};R=[]
    for l in open(p,encoding='utf-8').read().split('\n'):
        if l[:2]=='(L': _,k,r=l[:-1].split(' ',2); q=r.split(' '); L[int(k)]=q
        elif l[:2]=='(E': _,k,r=l[:-1].split(' ',2); E[int(k)]=r
        elif (m:=D.match(l)): R.append(m)
    return L,E,R
def lv(L,k):
    q=L[k]
    if q[0]=='zero': return '0'
    if q[0]=='param': return q[1].strip('"')
    if q[0]=='succ': return lv(L,int(q[1]))+'+1'
    return '%s(%s,%s)'%(q[0],lv(L,int(q[1])),lv(L,int(q[2])))
def consts(L,E,k):
    seen=set();st=[k];r=[]
    while st:
        x=st.pop()
        if x in seen or x not in E: continue
        seen.add(x); q=E[x].split(' ',1)
        if q[0]=='const':
            m=re.match(r'("(?:[^"\\]|\\.)*") \(([^)]*)\)',q[1]); r.append((m[1].strip('"'),[lv(L,int(i)) for i in m[2].split()]))
        elif q[0] in('app','lam','pi','let'): st+=[int(i) for i in q[1].split(' ')[:3] if i.isdigit()]
        elif q[0]=='proj': st.append(int(q[1].rsplit(' ',1)[1]))
    return r
cs=set()
for p in open(lst,encoding='utf-8').read().split('\n')[::-1]:
    if not p or '"%s"'%name not in open(p,encoding='utf-8').read(): continue
    L,E,R=parse(p); h=[m for m in R if m[2]=='"%s"'%name]
    if h: cs={c for c,_ in consts(L,E,int(h[0][5]))}; break
print(len(cs),'constants')
for p in glob.glob(d+'/*.sexp'):
    s=open(p,encoding='utf-8').read()
    if not any(('"%s" ('%c) in s for c in cs): continue
    L,E,R=parse(p)
    for m in R:
        n=m[2].strip('"')
        if n in cs:
            z=sorted({'%s.{%s}'%(c,','.join(ls)) for c,ls in consts(L,E,int(m[4])) if rx.search('%s.{%s}'%(c,','.join(ls)))})
            if z: print(m[1],n,'|',m[3],'|',' ; '.join(z)[:300])
