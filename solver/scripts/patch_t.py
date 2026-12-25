# patch.py OUT LIST NEWLIST REWRITE.sexp..: rewritten declarations put into the exports of LIST.
# A declaration of a rewrite replaces the one of its name in that one's module (a new helper goes to the module of
# the rewrite's named declaration); a rewrite "helper" that another module declares later is left out there.
import sys,re,os
out,lst,new,*rw=sys.argv[1:]
os.makedirs(out,exist_ok=True)
D=re.compile(r'^\((def|thm|opaque|axiom|ind|ctor|rec|quot) ("(?:[^"\\]|\\.)*"|\(u [^)]*\))')
paths=[l.rstrip('\n') for l in open(lst,encoding='utf-8')]
rws=[]
for r in rw:
    L=open(r,encoding='utf-8').read().split('\n'); names=[m[2] for l in L if (m:=D.match(l))]
    rws.append((r,L,names))
want={n for _,_,ns in rws for n in ns}
pat=re.compile('|'.join(re.escape(n) for n in want))
where={}; text={}
for i,p in enumerate(paths):
    s=open(p,encoding='utf-8').read()
    if not pat.search(s): continue
    for l in s.split('\n'):
        m=D.match(l)
        if m and m[2] in want: where.setdefault(m[2],i); text[i]=s
def renum(l,de,dl):
    # shift expression numbers by de, level numbers by dl
    if l.startswith('(L '):
        m=re.match(r'\(L (\d+) (.*)\)$',l); r=m[2]
        k=r.split(' ',1)[0]
        if k in('succ','max','imax'): r=re.sub(r'\d+',lambda x:str(int(x[0])+dl),r)
        return '(L %d %s)'%(int(m[1])+dl,r)
    m=re.match(r'\(E (\d+) (\w+) ?(.*)\)$',l,re.S)
    if m:
        k,r=m[2],m[3]; sh=lambda s,d:re.sub(r'\d+',lambda x:str(int(x[0])+d),s)
        if k=='sort': r=sh(r,dl)
        elif k=='const':
            q=r.rindex('('); r=r[:q]+sh(r[q:],dl)
        elif k in('app','lam','pi','let'): 
            f=re.match(r'([\d ]*\d)(.*)$',r,re.S); r=sh(f[1],de)+f[2]
        elif k=='proj':
            q=r.rindex(' '); r=r[:q+1]+str(int(r[q+1:])+de)
        elif k not in('bvar','natlit','strlit'): raise SystemExit('expression '+l)
        return '(E %d %s%s)'%(int(m[1])+de,k,' '+r if r else '')
    m=D.match(l)
    if m:
        rest=l[m.end():]; q=re.match(r' \([^)]*\) (\d+)(?: (\d+))?(.*)$',rest,re.S); ps=re.match(r' \([^)]*\) ',rest)[0]
        if m[1] in('def','thm','opaque'): return '(%s %s%s%d %d%s'%(m[1],m[2],ps,int(q[1])+de,int(q[2])+de,q[3])
        raise SystemExit('declaration '+l[:80])
    return None
def homeOf(names):
    if "\"not_surjective_of_ordinal\"" in names: return where["\"not_surjective_of_ordinal\""]
    if not any(n in where for n in names): return where['"Cardinal.infinite_pigeonhole"']   # all new
    return max(where[n] for n in names if n in where and n==names[-1] or n in where and n==names[-2])if len(names)>1 else where[names[0]]
done=set()
for r,L,names in sorted(rws,key=lambda x:homeOf(x[2])):
    home=homeOf(names)   # the module of its last declaration that the exports have
    s=text.get(home) or open(paths[home],encoding='utf-8').read()
    lines=s.split('\n')
    me=max([int(x) for x in re.findall(r'^\(E (\d+)',s,re.M)]+[0])+1; ml=max([int(x) for x in re.findall(r'^\(L (\d+)',s,re.M)]+[0])+1
    put=[]
    for l in L:
        m=D.match(l)
        if m and m[2] in done: continue
        if m and m[2] in where and where[m[2]]<home: continue
        if m: done.add(m[2])
        x=renum(l,me,ml)
        if x: put.append(x)
    ns=set(names); keep=[l for l in lines if not((m:=D.match(l)) and m[2] in ns)]
    text[home]='\n'.join([l for l in keep if l][:-1]+put)+'\n)\n'
    for n in names:
        i=where.get(n)
        if i is not None and i>home: text[i]='\n'.join(l for l in text[i].split('\n') if not((m:=D.match(l)) and m[2]==n))
    print(os.path.basename(r),'->',os.path.basename(paths[home]),[n for n in names if n not in where])
for i,s in text.items():
    p=out+'/'+os.path.basename(paths[i]); open(p,'w',encoding='utf-8',newline='\n').write(s); paths[i]=os.path.abspath(p).replace('\\','/')
open(new,'w',encoding='utf-8',newline='\n').write('\n'.join(paths)+'\n')
# names to add to the needed list
print(sorted(n for n in want if n not in where))
