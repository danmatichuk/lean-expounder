# show.py FILE.sexp NAME [chars]: a declaration's type and value
import re,sys
sys.stdout.reconfigure(encoding='utf-8'); sys.setrecursionlimit(100000)
s=open(sys.argv[1],encoding='utf-8').read(); W=int(sys.argv[3]) if len(sys.argv)>3 else 1800
E={};L={}
for l in s.split('\n'):
    m=re.match(r'\((E|L) (\d+) (.*)\)$',l)
    if m: (E if m[1]=='E' else L)[int(m[2])]=m[3]
def lv(i):
    p=L[i].split(' ')
    if p[0]=='zero': return '0'
    if p[0]=='succ': return lv(int(p[1]))+'+1'
    if p[0]=='param': return p[1].strip('"')
    return p[0]+'('+lv(int(p[1]))+','+lv(int(p[2]))+')'
def sh(i):
    p=E[i].split(' ',1); k=p[0]; r=p[1] if len(p)>1 else ''
    if k=='bvar': return '#'+r
    if k=='sort': return 'Sort '+lv(int(r))
    if k=='const':
        n,q=r.rsplit('(',1); return n.strip().strip('"')+'.{'+','.join(lv(int(x)) for x in q[:-1].split())+'}'
    if k=='app':
        a,b=map(int,r.split()); xs=[sh(b)]
        while E[a].startswith('app '): a,b=map(int,E[a].split()[1:]); xs.append(sh(b))
        return '('+sh(a)+' '+' '.join(xs[::-1])+')'
    if k in('lam','pi'): a,b=map(int,r.split()[:2]); return '('+k+' '+sh(a)+'. '+sh(b)+')'
    if k=='let': a,b,c=map(int,r.split()[:3]); return '(let '+sh(a)+' := '+sh(b)+' in '+sh(c)+')'
    if k=='proj': q=r.rsplit(' ',1); return sh(int(q[1]))+'.'+q[0].split()[-1]
    return k+' '+r
for m in re.finditer(r'^\((\w+) "'+re.escape(sys.argv[2])+r'" (\([^)]*\)) (\d+)(?: (\d+))?',s,re.M):
    print(m[1],m[2],sh(int(m[3]))[:W]); 
    if m[4] and m[1] in('def','thm','opaque'): print(':=',sh(int(m[4]))[:W])
