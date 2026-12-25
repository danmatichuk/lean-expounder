"""Root failures of a relevel run: failing units none of whose direct dependencies failed.
usage: roots.py deps.tsv run.out"""
import sys, re
sys.stdout.reconfigure(encoding="utf-8")
bad = {}; 
for line in open(sys.argv[2], encoding="utf-8", errors="replace"):
    m = re.match(r"    (.*?): (PROOF-HEIGHTS|HEIGHTS \(statement\)|HEIGHTS) ", line)
    if m: bad[m.group(1)] = m.group(2)
stmt = {n for n, k in bad.items() if k != "PROOF-HEIGHTS"}
deps = {}
for line in open(sys.argv[1], encoding="utf-8", errors="replace"):
    p = line.rstrip("\n").split("\t")
    if len(p) >= 2 and p[1] in bad: deps.setdefault(p[1], set()).update(p[2:])
roots = [n for n in bad if not (deps.get(n, set()) & stmt - {n})]
rs = [n for n in roots if bad[n] != "PROOF-HEIGHTS"]; rp = [n for n in roots if bad[n] == "PROOF-HEIGHTS"]
print("failing units: %d (statement or definition %d, proof only %d)" % (len(bad), len(stmt), len(bad) - len(stmt)))
print("roots: statement or definition %d, proof only %d" % (len(rs), len(rp)))
print("-- statement/definition roots"); [print(n) for n in rs]
print("-- proof-only roots"); [print(n) for n in rp]
