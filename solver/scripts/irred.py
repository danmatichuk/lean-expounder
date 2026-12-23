"""irred.py: Mathlib's irreducible definitions (X := wrapped.0 with an equation X_def), one line X<TAB>X_def<TAB>module<TAB>value start"""
import re, os, sys
names = {}
for l in open('deps_er.tsv', encoding='utf-8'):
    f = l.rstrip('\n').split('\t')
    if len(f) > 1: names.setdefault(f[1], f[0])
done = set()
for d in sys.argv[1:]:
    for f in sorted(os.listdir(d)):
        t = open(d + '/' + f, encoding='utf-8').read()
        if 'wrapped._@' not in t: continue
        E = dict(re.findall(r'^\(E (\d+) ([^\n]*)\)$', t, re.M))
        for m in re.finditer(r'^\(def "([^"]*)" \(([^)]*)\) (\d+) (\d+)', t, re.M):
            if m[1] in done: continue
            e = E.get(m[4], ''); 
            if e.startswith('proj'):
                h = E.get(e.split()[-1], '')
                if 'wrapped._@' in h: done.add(m[1]); print(m[1], names.get(m[1] + '_def') and m[1] + '_def', f, e, h[:60], sep='\t')
