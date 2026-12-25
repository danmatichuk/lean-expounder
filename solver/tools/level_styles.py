"""Style of level parameters, from mlcheck's MLCHECK_LUSES listing (with its sort entries, *|level) and the
MLCHECK_DEPS listing: a parameter is of type style if it only occurs under a successor (Type u), in the
sorts of the declaration and, bare, only in level arguments for type-style parameters of other constants.
An inductive type, its constructors and its recursors agree.
usage: level_styles.py luses.tsv deps.tsv   (writes <luses.tsv>.style: name, tab, one 0/1 per parameter)"""
import sys, re, collections
sys.stdout.reconfigure(encoding="utf-8")
sys.setrecursionlimit(100000)
def parse(s):
    pos = 0
    def p():
        nonlocal pos
        if s.startswith("max(", pos) or s.startswith("imax(", pos):
            k = "imax" if s[pos] == "i" else "max"; pos += len(k) + 1
            a = p(); pos += 1; b = p(); pos += 1
            return (k, a, b)
        if s[pos] == "(":
            pos += 1; a = p(); pos += 3
            return ("s", a)
        m = re.compile(r"[^,()+;]+").match(s, pos); pos = m.end(); t = m.group(0)
        return ("n", 0) if t == "0" else ("p", t)
    return p()
def bare(t):
    k = t[0]
    if k == "p": return frozenset([t[1]])
    if k in ("n", "s"): return frozenset()
    return bare(t[1]) | bare(t[2])
cache = {}
def bareOf(l):
    r = cache.get(l)
    if r is None: r = cache[l] = bare(parse(l))
    return r
params = {}; sortBare = collections.defaultdict(set); calls = collections.defaultdict(list)   # callee -> [(caller, (bare sets per argument))]
for line in open(sys.argv[1], encoding="utf-8", errors="replace"):
    f = line.rstrip("\n").split("\t")
    name = f[0]; ps = [x for x in (f[1].split(",") if len(f) > 1 else []) if x]
    if name in params and len(f) <= 2: continue
    params[name] = ps
    if not ps: continue
    for u in f[2:]:
        c, ls = u.rsplit("|", 1)
        bs = tuple(bareOf(l) for l in ls.split(";"))
        if c == "*": sortBare[name] |= bs[0]
        elif any(bs): calls[c].append((name, bs))
kind = {}; deps = {}
for line in open(sys.argv[2], encoding="utf-8", errors="replace"):
    f = line.rstrip("\n").split("\t")
    if len(f) >= 2: kind[f[1]] = f[0]; deps[f[1]] = [d for d in f[2:] if d]
# slots (name, index) of one block agree
par = {}
def find(x):
    while par.setdefault(x, x) != x: par[x] = par[par[x]]; x = par[x]
    return x
def union(a, b):
    a, b = find(a), find(b)
    if a != b: par[b] = a
for n, k in kind.items():
    if n not in params: continue
    ind = None
    if k == "ctor":
        cands = [d for d in deps[n] if kind.get(d) == "ind" and n.startswith(d + ".")]
        if cands: ind = max(cands, key=len)
    elif k == "rec":
        m = re.match(r"(.*)\.rec(_\d+)?$", n)
        if m: ind = m.group(1)
    if ind is None or ind not in params: continue
    o = len(params[n]) - len(params[ind])
    if o not in (0, 1): continue
    for j in range(len(params[ind])): union((ind, j), (n, j + o))
sortSlot = set(); todo = []
def mark(n, j):
    r = find((n, j))
    if r not in sortSlot: sortSlot.add(r); todo.append(r)
for n, bs in sortBare.items():
    for j, p in enumerate(params[n]):
        if p in bs: mark(n, j)
members = collections.defaultdict(list)
for n, ps in params.items():
    for j in range(len(ps)): members[find((n, j))].append((n, j))
while todo:
    r = todo.pop()
    for (c, j) in members[r]:
        for caller, bs in calls.get(c, ()):
            if j < len(bs) and bs[j]:
                cps = params[caller]
                for i, p in enumerate(cps):
                    if p in bs[j]: mark(caller, i)
nt = ns = 0
with open(sys.argv[1] + ".style", "w", encoding="utf-8", newline="\n") as out:
    for n, ps in params.items():
        if not ps: continue
        bits = "".join("0" if find((n, j)) in sortSlot else "1" for j in range(len(ps)))
        nt += bits.count("1"); ns += bits.count("0")
        if "1" in bits: out.write(n + "\t" + bits + "\n")
print("level parameters: %d of type style, %d of sort style" % (nt, ns))
