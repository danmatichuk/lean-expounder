# cone.py OUT NAME..: what the roots (needed declarations that no needed one uses) reach with the rewrites in place; is NAME reached, and by whom
import sys,re,glob,collections
sys.stdout.reconfigure(encoding='utf-8')
need=set(l.rstrip('\r\n') for l in open('neededi.txt',encoding='utf-8')); D={}
for l in open('deps.tsv',encoding='utf-8'):
    f=l.rstrip('\r\n').split('\t')
    if f[1] in need: D.setdefault(f[1],set()).update(x for x in f[2:] if x)
roots=[r for r in sys.argv[2].split(',')]
def nm(s): return s[1:-1] if s[0]=='"' else bytes(int(x) for x in s[3:-1].split()).decode()
N=r'("(?:[^"\\]|\\.)*"|\(u [^)]*\))'
for p in glob.glob('C:/Users/user/machine-a-transfer/universe-rewrites/*.sexp'):
    E={}
    for l in open(p,encoding='utf-8'):
        if m:=re.match(r'\(E (\d+) const '+N,l): E[int(m[1])]={nm(m[2])}
        elif m:=re.match(r'\(E (\d+) proj '+N+r' \d+ (\d+)',l): E[int(m[1])]={nm(m[2])}|E[int(m[3])]
        elif m:=re.match(r'\(E (\d+) (app|lam|pi|let) ([\d ]+)',l): E[int(m[1])]=set().union(*(E.get(int(x),set()) for x in m[3].split()[:3 if m[2]=='let' else 2]))
        elif m:=re.match(r'\((def|thm) '+N+r' \([^)]*\) (\d+) (\d+)',l): D[nm(m[2])]=E.get(int(m[3]),set())|E.get(int(m[4]),set())
P={r:None for r in roots}; st=list(roots)
while st:
    n=st.pop()
    for x in D.get(n,()):
        if x not in P: P[x]=n; st.append(x)
open(sys.argv[1],'w',encoding='utf-8',newline='\n').write('\n'.join(sorted(P))+'\n')
print(len(roots),'roots',sorted(roots)[:6],len(need),'->',len(P))
U=collections.defaultdict(list)
for n in P:
    for x in D.get(n,()): U[x].append(n)
for n in sys.argv[3:]: print(n,'REACHED by '+', '.join(sorted(U[n])[:6]) if n in P else 'not reached')
