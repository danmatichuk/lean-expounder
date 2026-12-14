"""Level instances at which a theorem's cone is used, from mlcheck's MLCHECK_LUSES listing.
usage: level_instances.py luses.tsv [deps.tsv] root [root ...]   (writes <luses.tsv>.inst: name, tab, levels)"""
import sys, re, collections
sys.stdout.reconfigure(encoding="utf-8")
sys.setrecursionlimit(100000)
def parse(s):
    pos = 0
    def p():
        nonlocal pos
        if s.startswith("max(", pos) or s.startswith("imax(", pos):
            k = "imax" if s[pos] == "i" else "max"; pos += len(k) + 1
            a = p(); assert s[pos] == ","; pos += 1; b = p(); assert s[pos] == ")"; pos += 1
            return (k, a, b)
        if s[pos] == "(":
            pos += 1; a = p(); assert s.startswith("+1)", pos), s; pos += 3
            return ("s", a)
        m = re.compile(r"[^,()+;]+").match(s, pos); pos = m.end(); t = m.group(0)
        return ("n", 0) if t == "0" else ("p", t)
    r = p(); assert pos == len(s), s
    return r
def ev(t, env):
    k = t[0]
    if k == "n": return 0
    if k == "p": return env[t[1]]
    if k == "s": return ev(t[1], env) + 1
    a, b = ev(t[1], env), ev(t[2], env)
    if k == "max": return max(a, b)
    return 0 if b == 0 else max(a, b)
params = {}; uses = {}
cache = {}
for line in open(sys.argv[1], encoding="utf-8", errors="replace"):
    f = line.rstrip("\n").split("\t")
    name = f[0]; ps = [x for x in (f[1].split(",") if len(f) > 1 else []) if x]
    us = []
    for u in f[2:]:
        c, ls = u.rsplit("|", 1)
        if c == "*": continue   # a sort (for level_styles.py)
        tl = []
        for l in ls.split(";"):
            if l not in cache: cache[l] = parse(l)
            tl.append(cache[l])
        us.append((c, tuple(tl)))
    if name in params and not us and not ps: continue
    params[name] = ps; uses[name] = us
# constants used without level arguments (not in the listing): from the dependency listing, if given
roots = sys.argv[2:]
if roots and roots[0].endswith(".tsv"):
    for line in open(roots[0], encoding="utf-8", errors="replace"):
        f = line.rstrip("\n").split("\t")
        if len(f) < 2 or f[1] not in uses: continue
        have = {c for c, _ in uses[f[1]]}
        uses[f[1]].extend((d, ()) for d in set(f[2:]) if d and d not in have)
    roots = roots[1:]
inst = collections.defaultdict(set); todo = []
for r in roots:
    if r in params: inst[r].add(()); todo.append((r, ()))
while todo:
    n, lv = todo.pop()
    ps = params.get(n)
    if ps is None or len(ps) != len(lv): continue
    env = dict(zip(ps, lv))
    for c, tl in uses[n]:
        v = tuple(ev(t, env) for t in tl)
        if v not in inst[c]:
            inst[c].add(v); todo.append((c, v))
tot = sum(len(v) for v in inst.values())
print("declarations with level parameters reached: %d, instances: %d" % (len(inst), tot))
hist = collections.Counter(); hi = collections.Counter()
for c, vs in inst.items():
    hist[len(vs)] += 1
    for v in vs: hi[max(v) if v else 0] += 1
print("instances per declaration:", sorted(hist.items())[:12], "max", max(hist))
print("instances by largest level argument:", sorted(hi.items()))
big = sorted(((max(v), c, v) for c, vs in inst.items() for v in vs if v and max(v) >= 3), reverse=True)
print("instances with a level argument >= 3: %d; declarations: %d" % (len(big), len({c for _, c, _ in big})))
for m, c, v in big[:40]: print("  ", c, v)
with open(sys.argv[1] + ".inst", "w", encoding="utf-8", newline="\n") as out:
    for c, vs in inst.items():
        for v in vs:
            if v: out.write(c + "\t" + ",".join(map(str, v)) + "\n")
