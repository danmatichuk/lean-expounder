# raised.py LIST DIR CONST: declarations whose type has CONST at a level with a successor in it (first ones)
import re,sys,os
sys.stdout.reconfigure(encoding='utf-8')
c=sys.argv[3]; k=0; W=int(sys.argv[4]) if len(sys.argv)>4 else 25
for p in open(sys.argv[1]):
    q=os.path.join(sys.argv[2],re.split(r'[\\/]',p.strip())[-1])
    if not os.path.exists(q): continue
    s=open(q,encoding='utf-8').read()
    if '"%s"'%c not in s: continue
    L={}; E={}
    for l in s.split('\n'):
        if l.startswith('(L '): f=l[1:-1].split(' ',3); L[f[1]]=(f[2],f[3] if len(f)>3 else '')
        elif l.startswith('(E '): f=l[1:-1].split(' ',3); E[f[1]]=(f[2],f[3])
        else:
            m=re.match(r'\((def|thm|ind|ctor|opaque) ("(?:[^"\\]|\\.)*") \([^)]*\) (\d+)',l)
            if not m: continue
            st=[m[3]]; seen=set(); hit=False
            while st and not hit:
                e=st.pop()
                if e in seen or e not in E: continue
                seen.add(e); t,a=E[e]
                if t=='const':
                    if a.startswith('"%s" ('%c):
                        for x in a[a.rindex('(')+1:-1].split():
                            y=[x]
                            while y:
                                z=L[y.pop()]
                                if z[0]=='succ': hit=True
                                if z[0] in('max','imax'): y+=z[1].split()
                elif t in('app','lam','pi','let','proj'): st+=re.findall(r'\d+',re.sub(r'"[^"]*"','',a))
            if hit: print(os.path.basename(q),m[1],m[2]); k+=1
            if k>=W: sys.exit()
