"""outside_uses.tsv from the scan of the derivations (outside.sh): python3 outside.py OUT [FINAL ..]"""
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
imported = set()          # declarations that another module's derivation names
below = collections.defaultdict(set)   # declaration -> theorems its type or (not a proof) value names
defs = collections.defaultdict(set)    # the same, the definitions
users = collections.defaultdict(set)
for f in sorted(glob.glob("usea0*.use.tsv") + glob.glob("used0*.use.tsv")):
    for l in open(f, encoding="utf-8"):
        p = l.rstrip("\n").split("\t")
        if p[0] == "derivation":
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
# what a later module could still use, though none of today's does: every declaration with a name a source
# can write, and what is below the types, and the definitions' values, of those. The rest cannot be reached:
# hidden names (private ones, and those of the helpers Lean makes for a part of a term) that are not below.
# A helper counts as hidden only if the declaration it was made for is in the export: Lean can have put the
# value of one that is not into a term of another module (Equiv.field._proof_15, without Equiv.field).
# X._simp_N does not count as hidden: the simp set, which other modules import, names it
helper = re.compile(r"\.(_proof_\d|match_\d|_f$|_f\.|_unary|_mutual|_sparseCasesOn|_auto_\d|_aux_|_abel_|_part_|_nativeDecide|_sizeOf_\d)")


def hidden(c):
    if c.startswith("_private."):
        return True
    m = helper.search(c)
    return m is not None and c[:m.start()] in home


# made for a declaration when a module that can name it asks for them: its equations, a match's splitter ..
made = collections.defaultdict(set)
for c in home:
    m = re.search(r"\.(eq_\d+|eq_def|eq_unfold|splitter|congr_simp|congr_eq_\d+|hcongr_\d+|injEq|inj|rec|recOn|casesOn|noConfusion|noConfusionType|below|brecOn|ctorIdx|sizeOf_spec|_simp_\d+|_simp_\d+_\d+)$", c)
    if m and c[:m.start()] in home:
        made[c[:m.start()]].add(c)
seen = set(c for c in home if not hidden(c))
nopen = sum(1 for c in seen if prop[c])
todo = list(seen)
while todo:
    c = todo.pop()
    for t in list(below.get(c, ())) + list(defs.get(c, ())) + list(made.get(c, ())):
        if t not in seen:
            seen.add(t)
            todo.append(t)
for c in seen:
    if prop[c] and c not in reasons:
        reasons[c].append("reachable")
n = sum(prop.values())
hid = [c for c in prop if prop[c] and hidden(c)]
print("theorems with hidden names", len(hid), "of them named by another module", sum(1 for c in hid if c in imported),
      "reachable through types and values", sum(1 for c in hid if c in seen))
print("only reachable", sum(1 for c in reasons if reasons[c] == ["reachable"]), "unreachable and unused outside", sum(1 for c in prop if prop[c] and c not in reasons))
print("definitions: all", sum(1 for c in prop if not prop[c]), "not named outside", sum(1 for c in prop if not prop[c] and c not in imported),
      "of them hidden names", sum(1 for c in prop if not prop[c] and c not in imported and hidden(c)),
      "unreachable", sum(1 for c in prop if not prop[c] and c not in imported and c not in seen))
kernel = [c for c in reasons if not set(reasons[c]) <= {"unfolded", "reached", "reachable"}]
with open(sys.argv[1], "w", encoding="utf-8", newline="\n") as o:
    o.write("# theorems used outside their own modules: module, Lean name, reasons\n")
    o.write("# from the 5882 derivations of .../scratchpad/lin12rb/certs; make it again when they change (WORK/kernel-sample/outside.sh, outside.py)\n")
    o.write("# named: another module's derivation names it (any node, proofs too); code: the checker's ML does (Sem_Cert.natops); final: no declaration uses it, a result;\n")
    o.write("# unfolded: named below the type or value of something imported, or below the statement of a theorem listed here\n")
    o.write("# reached: only through definitions named there (types, and values of definitions, to any depth)\n")
    o.write("# reachable: not used outside today, but a module added later could name it, or reach it that way; a theorem not listed at all can't be\n")
    for c in sorted(reasons, key=lambda c: (home[c], c)):
        o.write("%s\t%s\t%s\n" % (home[c], c, ",".join(sorted(reasons[c]))))
with open(sys.argv[1].replace(".tsv", "_defs.tsv"), "w", encoding="utf-8", newline="\n") as o:
    o.write("# the declarations that are not proofs, the same way: module, Lean name, named (another module's derivation names it) or reachable;\n")
    o.write("# one not listed at all can't be reached from another module\n")
    for c in sorted((c for c in prop if not prop[c] and (c in imported or c in seen)), key=lambda c: (home[c], c)):
        o.write("%s\t%s\t%s\n" % (home[c], c, "named" if c in imported else "reachable"))
# the same by module, for sem_outside_uses: OUT without .tsv, a directory; every module has a file, if an empty one
import os
d = sys.argv[1].replace(".tsv", "")
if d != "/dev/null":
    os.makedirs(d, exist_ok=True)
    lines = collections.defaultdict(list)
    for c in home:
        lines[home[c]]
    for c in sorted(reasons):
        lines[home[c]].append("%s\t%s\t%s\n" % (home[c], c, ",".join(sorted(reasons[c]))))
    for c in sorted(c for c in prop if not prop[c] and (c in imported or c in seen)):
        lines[home[c]].append("%s\t%s\t%s\n" % (home[c], c, "named" if c in imported else "reachable"))
    for m in lines:
        with open(d + "/" + m + ".tsv", "w", encoding="utf-8", newline="\n") as o:
            o.write("".join(lines[m]))
print("theorems", n, "listed", len(reasons), "named/code/final", len(kernel), "imported declarations", len(imported))
print("code names", len(set(code)), "not in the derivations:", missing)
print("used by nothing:", sum(1 for c in prop if prop[c] and c not in users))
big = {l.split("\t")[2].strip() for l in open("pr.tsv", encoding="utf-8")}
print("of the 406: kernel", len(big & set(kernel)), "all", len(big & set(reasons)))
