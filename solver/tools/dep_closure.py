"""Closure of declarations needed by a target, from mlcheck's MLCHECK_DEPS listing.

usage: closure.py deps.tsv target [target ...] > needed.txt
"""
import sys
sys.stdout.reconfigure(encoding="utf-8")

deps = {}
kind = {}
with open(sys.argv[1], encoding="utf-8", errors="replace") as f:
    for line in f:
        p = line.rstrip("\n").split("\t")
        if len(p) < 2:
            continue
        k, name = p[0], p[1]
        kind[name] = k
        deps.setdefault(name, set()).update(x for x in p[2:] if x)

todo = [t for t in sys.argv[2:]]
seen = set()
missing = set()
while todo:
    n = todo.pop()
    if n in seen:
        continue
    seen.add(n)
    if n not in deps:
        missing.add(n)
        continue
    todo.extend(deps[n] - seen)

sys.stderr.write("declarations listed: %d, needed: %d, not listed: %d\n" % (len(deps), len(seen), len(missing)))
sys.stderr.write("not listed (first 20): %s\n" % sorted(missing)[:20])
for n in sorted(seen):
    print(n)
