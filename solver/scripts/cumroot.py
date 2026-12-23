"""cumroot.py CUMALL [NAMES]: from the [cum] lines the constants that depend on a level for a reason of their own (roots), by how many depend on them"""
import re, sys, collections
g = collections.defaultdict(set)
for l in open(sys.argv[1], encoding='utf-8', errors='replace'):
    m = re.match(r'\[cum\] (.*?): (.*?) level', l)
    if m and m[1] != m[2]: g[m[1]].add(m[2])
    elif m: g[m[1]]
roots = collections.Counter(); rd = collections.defaultdict(set)
def reach(n):
    seen = {n}; st = [n]
    while st:
        for y in g.get(st.pop(), ()):
            if y not in seen: seen.add(y); st.append(y)
    return seen
if len(sys.argv) > 2:
    for n in sys.argv[2:]:
        r = reach(n); print(n, '->', sorted(x for x in r if x not in g)[:12])
else:
    for n in g:
        for x in reach(n):
            if x not in g: roots[x] += 1
    for x, k in roots.most_common(45): print(k, x)
