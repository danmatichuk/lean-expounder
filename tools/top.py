"""top.py LIST PREFIX N: the N constants from outside the modules PREFIX.* that most of these modules name, as roots for slice.py"""
import collections, os, re, sys
lst, pre, n = sys.argv[1], sys.argv[2], int(sys.argv[3]); C = collections.Counter(); own = set(); k = 0
S = re.compile(r'^\(E \d+ const "((?:[^"\\]|\\.)*)"'); D = re.compile(r'^\((?:def|thm|opaque|axiom|ind|ctor|rec|quot) "((?:[^"\\]|\\.)*)"')
for l in open(lst, encoding="utf-8-sig"):
    f = re.sub("^trusted ", "", l.strip())
    if not os.path.basename(f).startswith(pre): continue
    k += 1; seen = set()
    for x in open(f, encoding="utf-8"):
        m = S.match(x)
        if m: seen.add(m[1]); continue
        m = D.match(x)
        if m: own.add(m[1])
    C.update(seen)
print(k, "modules,", len(C), "constants", file=sys.stderr)
r = [(c, x) for x, c in C.most_common() if x not in own][:n]; print("the last one is in", r[-1][0], "modules", file=sys.stderr)
for c, x in r: print(re.sub(r"\\(.)", r"\1", x))
