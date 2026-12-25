import re,sys,glob
have=set()
for l in open('fnc.list',encoding='utf-8'):
    p=l.strip()
    if '/fnc/' in p or p.startswith('fnc'):
        for m in re.finditer(r'^\(thm "([^"]*)\._stage"',open(p,encoding='utf-8').read(),re.M): have.add(m[1])
print(len(have))
for mod,n in [('Mathlib.Topology.Algebra.InfiniteSum.Defs','tsum_def'),('Mathlib.MeasureTheory.Measure.Map','MeasureTheory.Measure.map_def'),('Mathlib.MeasureTheory.Measure.Haar.OfBasis','Module.Basis.addHaar_def')]:
    import os
    p=[x for x in ('exp_fv/%s.sexp'%mod,'exp_fv/%s.impl.sexp'%mod) if os.path.exists(x)][0]
    E={};t=open(p,encoding='utf-8').read()
    for m in re.finditer(r'^\(E (\d+) (.*)\)$',t,re.M): E[int(m[1])]=m[2]
    m=re.search(r'^\(thm "%s" \(.*?\) (\d+)'%re.escape(n),t,re.M)
    S=set();st=[int(m[1])];C=set()
    while st:
        x=st.pop()
        if x in S or x not in E: continue
        S.add(x);b=E[x]
        if b.startswith('const'):
            q=re.match(r'const "([^"]*)" \((.*)\)',b)
            if q[2]: C.add(q[1])
        elif b.split()[0] in('app','lam','pi'): st+=map(int,b.split()[1:3])
        elif b.startswith('proj'): st.append(int(b.split()[-1]))
    print(n,'missing',[c for c in sorted(C) if c not in have])
