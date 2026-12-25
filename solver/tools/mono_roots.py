"""Root failures of a monomorphic relevel run (MLCHECK_MONO + MLCHECK_RELEVEL): failing instances none of
whose direct dependencies (as instances) failed in statement or definition.
usage: mono_roots.py luses.tsv deps.tsv luses.tsv.inst run.out [luses.tsv.style]"""
import sys, re, collections, os
NONZERO = bool(os.environ.get("MLCHECK_MONO_NONZERO"))   # the classes of a run with that option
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
def ev(t, env):
    k = t[0]
    if k == "n": return 0
    if k == "p": return env[t[1]]
    if k == "s": return ev(t[1], env) + 1
    a, b = ev(t[1], env), ev(t[2], env)
    if k == "max": return max(a, b)
    return 0 if b == 0 else max(a, b)
params = {}; uses = {}; cache = {}
for line in open(sys.argv[1], encoding="utf-8", errors="replace"):
    f = line.rstrip("\n").split("\t")
    name = f[0]; ps = [x for x in (f[1].split(",") if len(f) > 1 else []) if x]
    us = []
    for u in f[2:]:
        c, ls = u.rsplit("|", 1)
        if c == "*": continue
        tl = []
        for l in ls.split(";"):
            if l not in cache: cache[l] = parse(l)
            tl.append(cache[l])
        us.append((c, tuple(tl)))
    if name in params and not us and not ps: continue
    params[name] = ps; uses[name] = us
for line in open(sys.argv[2], encoding="utf-8", errors="replace"):
    f = line.rstrip("\n").split("\t")
    if len(f) < 2: continue
    if f[1] not in uses: params.setdefault(f[1], []); uses[f[1]] = []
    have = {c for c, _ in uses[f[1]]}
    uses[f[1]].extend((d, ()) for d in set(f[2:]) if d and d not in have)
def recInd(n):
    m = re.match(r"(.*)\.rec(_\d+)?$", n)
    return m.group(1) if m else None
style = {}
if len(sys.argv) > 5:
    for line in open(sys.argv[5], encoding="utf-8", errors="replace"):
        f = line.rstrip("\n").split("\t")
        if len(f) == 2: style[f[0]] = f[1]
def mangle(n, v):
    st = style.get(n, "")
    cv = [2 if x >= 2 or (x == 1 and st[k:k+1] == "1") else x for k, x in enumerate(v)]
    if NONZERO: cv = [0 if x == 0 and st[k:k+1] != "1" else 2 for k, x in enumerate(v)]
    ind = recInd(n)
    if ind is not None and ind in params and len(params.get(n, [])) == len(params[ind]) + 1 and cv:
        rest = cv[1:]
        return ("{" + ",".join(map(str, rest)) + "}" if rest else "") + n + "@" + str(cv[0])
    return ("{" + ",".join(map(str, cv)) + "}" if cv else "") + n
inst = collections.defaultdict(set)
for line in open(sys.argv[3], encoding="utf-8", errors="replace"):
    f = line.rstrip("\n").split("\t")
    if len(f) == 2: inst[f[0]].add(tuple(int(x) for x in f[1].split(",")))
bad = {}
for line in open(sys.argv[4], encoding="utf-8", errors="replace"):
    m = re.match(r"    (.*?): (PROOF-HEIGHTS|HEIGHTS \(statement\)|HEIGHTS) ", line)
    if m and (m.group(1) not in bad or m.group(2) != "PROOF-HEIGHTS"): bad[m.group(1)] = m.group(2)
stmt = {n for n, k in bad.items() if k != "PROOF-HEIGHTS"}
deps = collections.defaultdict(set)
for n, ps in params.items():
    vs = inst.get(n) if ps else {()}
    if not vs: continue
    for v in vs:
        if len(v) != len(ps): continue
        me = mangle(n, v)
        if me not in bad: continue
        env = dict(zip(ps, v))
        for c, tl in uses[n]:
            deps[me].add(mangle(c, tuple(ev(t, env) for t in tl)))
roots = [n for n in bad if not ((deps.get(n, set()) & stmt) - {n})]
nodeps = [n for n in bad if n not in deps]
rs = [n for n in roots if bad[n] != "PROOF-HEIGHTS"]; rp = [n for n in roots if bad[n] == "PROOF-HEIGHTS"]
print("failing instances: %d (statement or definition %d, proof only %d); without a dependency record: %d" % (len(bad), len(stmt), len(bad) - len(stmt), len(nodeps)))
print("roots: statement or definition %d, proof only %d" % (len(rs), len(rp)))
print("-- statement/definition roots"); [print(n) for n in rs]
print("-- proof-only roots"); [print(n) for n in rp]
