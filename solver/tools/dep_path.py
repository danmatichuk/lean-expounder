"""A dependency path from a target down to a declaration. usage: path.py deps.tsv target decl [decl ...]"""
import sys
sys.stdout.reconfigure(encoding="utf-8")
deps = {}
for line in open(sys.argv[1], encoding="utf-8", errors="replace"):
    p = line.rstrip("\n").split("\t")
    if len(p) >= 2: deps[p[1]] = (p[0], set(x for x in p[2:] if x))
tgt = sys.argv[2]
par = {tgt: None}; q = [tgt]
for n in q:
    for d in deps.get(n, ("", ()))[1]:
        if d not in par: par[d] = n; q.append(d)
for w in sys.argv[3:]:
    if w not in par: print(w, ": not needed"); continue
    path = []; n = w
    while n is not None: path.append("%s[%s]" % (n, deps.get(n, ("?",))[0])); n = par[n]
    print(len(path), " <- ".join(path[:12]), "..." if len(path) > 12 else "")
