"""outside_uses.tsv from the scan of the certificates (outside.sh): python3 outside.py OUT [FINAL ..]"""
import collections
import glob
import re
import sys

home, prop = {}, {}
for l in open("all.decl.tsv", encoding="utf-8"):
    p = l.rstrip("\n").split("\t")
    if p[0] == "module":
        continue
    if p[1] in home:
        raise SystemExit("two declarations " + p[1])
    home[p[1]] = p[0]
    prop[p[1]] = p[3] == "1"
imported = set()          # declarations that another module's certificate names
below = collections.defaultdict(set)   # declaration -> theorems its type or (not a proof) value names
defs = collections.defaultdict(set)    # the same, the definitions
users = collections.defaultdict(set)
for f in sorted(glob.glob("usea0*.use.tsv") + glob.glob("used0*.use.tsv")):
    for l in open(f, encoding="utf-8"):
        p = l.rstrip("\n").split("\t")
        if p[0] == "cert":
            if p[1] not in home:
                raise SystemExit("no declaration " + p[1])
            if p[2] != home[p[1]]:
                imported.add(p[1])
        else:
            if p[6] == "type" or p[5] != "1":
                (below if prop[p[1]] else defs)[p[3]].add(p[1])
            if prop[p[1]]:
                users[p[1]].add(p[2])
reasons = collections.defaultdict(list)
for c in imported:
    if prop[c]:
        reasons[c].append("named")
text = open("CIC/Semantic/sem_cert.ML", encoding="utf-8").read()
tab = text[text.index("val natops =\n"):text.index("(* a theorem of the theory as an equation of HOL")]
code = ["ImplAux.NatOp." + e for m in re.findall(r"@\{thm natop_\w+\}, \[([^\]]*)\]", tab) for e in re.findall(r'"([^"]+)"', m)]
missing = [c for c in set(code) if c not in home]
for c in sorted(set(code) - set(missing)):
    reasons[c].append("code")
for c in sys.argv[2:] + sorted(c for c in prop if prop[c] and c not in users):   # used by nothing: results (GRHPort's go to HOL)
    if c not in home:
        raise SystemExit("no declaration " + c)
    reasons[c].append("final")
# below the type or value of something imported or listed, closed over the listed theorems' statements
todo = list(imported | set(reasons))
seen = set(todo)
while todo:
    for t in below.get(todo.pop(), ()):
        if t not in reasons or "unfolded" not in reasons[t]:
            reasons[t].append("unfolded")
        if t not in seen:
            seen.add(t)
            todo.append(t)
# the same through the definitions named there too, to any depth
todo = list(seen)
while todo:
    c = todo.pop()
    for t in list(below.get(c, ())) + list(defs.get(c, ())):
        if t not in seen:
            seen.add(t)
            todo.append(t)
            if prop[t]:
                reasons[t].append("reached")
n = sum(prop.values())
kernel = [c for c in reasons if not set(reasons[c]) <= {"unfolded", "reached"}]
with open(sys.argv[1], "w", encoding="utf-8", newline="\n") as o:
    o.write("# theorems used outside their own modules: module, Lean name, reasons\n")
    o.write("# from the 5882 certificates of .../scratchpad/lin12rb/certs; make it again when they change (WORK/kernel-sample/outside.sh, outside.py)\n")
    o.write("# named: another module's certificate names it (any node, proofs too); code: the checker's ML does (Sem_Cert.natops); final: no declaration uses it, a result;\n")
    o.write("# unfolded: named below the type or value of something imported, or below the statement of a theorem listed here\n")
    o.write("# reached: only through definitions named there (types, and values of definitions, to any depth)\n")
    for c in sorted(reasons, key=lambda c: (home[c], c)):
        o.write("%s\t%s\t%s\n" % (home[c], c, ",".join(sorted(reasons[c]))))
print("theorems", n, "listed", len(reasons), "named/code/final", len(kernel), "imported declarations", len(imported))
print("code names", len(set(code)), "not in the certificates:", missing)
print("used by nothing:", sum(1 for c in prop if prop[c] and c not in users))
big = {l.split("\t")[2].strip() for l in open("pr.tsv", encoding="utf-8")}
print("of the 406: kernel", len(big & set(kernel)), "all", len(big & set(reasons)))
