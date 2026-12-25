# wrap.py PATCH OUTDIR EXPORT.sexp.. (or @FILE with one export per line): the patches of the expounder's EXPOUND_WRAP put into the exports,
# each before its definition, whose value number is then the new one. Everything else is copied as it is. The patch says in which
# order its definitions come; an export without a patched definition is not written unless COPY=1. Names of the new theorems: OUTDIR/wp.names
import sys, re, os
pat, out, *src = sys.argv[1:]
if src[0][0] == "@": src = [l.strip() for l in open(src[0][1:], encoding="utf-8") if l.strip()]
os.makedirs(out, exist_ok=True)
# where each definition's patch is in the file
P = {}
with open(pat, "rb") as f:
    at = 0; nm = None
    for l in f:
        if l.startswith(b"D "): nm = l[2:].rstrip(b"\n").decode(); beg = at + len(l)
        elif l.startswith(b"V "): P[nm] = (beg, at, int(l[2:]))
        at += len(l)
pf = open(pat, "rb")
D = re.compile(r'^\(def ("[^"]*"|\(u[ \d]*\)) (\((?:[^()]|\([^()]*\))*\)) (\d+) (\d+)(.*)$')
name = lambda q: q[1:-1] if q[0] == '"' else bytes(int(x) for x in q[3:-1].split()).decode()
V = re.compile(r"%([EL])(\d+)"); defs = ths = mods = 0
names = open(out + "/wp.names", "w", encoding="utf-8", newline="\n")
for s in src:
    L = open(s, encoding="utf-8", newline="").read().split("\n")
    hit = {}
    n = {"E": 0, "L": 0}
    for i, l in enumerate(L):
        if l.startswith(("(E ", "(L ")): n[l[1]] = max(n[l[1]], int(l[3:].split(" ", 1)[0]) + 1)
        elif l.startswith("(def "):
            m = D.match(l)
            if m and name(m[1]) in P: hit[i] = m
    if not hit and not os.environ.get("COPY"): continue
    mods += 1
    with open(out + "/" + os.path.basename(s), "w", encoding="utf-8", newline="") as f:
        for i, l in enumerate(L):
            m = hit.get(i)
            if not m: f.write(l + ("\n" if i < len(L) - 1 else "")); continue
            b, e, v = P.pop(name(m[1])); pf.seek(b); X = pf.read(e - b).decode()
            hi = {"E": -1, "L": -1}
            for q in V.finditer(X): hi[q[1]] = max(hi[q[1]], int(q[2]))
            f.write(V.sub(lambda q: str(int(q[2]) + n[q[1]]), X))
            for t in re.findall(r'^\(thm ("[^"]*"|\(u[ \d]*\))', X, re.M): names.write(name(t) + "\n"); ths += 1
            f.write("(def %s %s %s %d%s\n" % (m[1], m[2], m[3], v + n["E"], m[5])); defs += 1
            for k in "EL": n[k] += hi[k] + 1
print(mods, "modules written,", defs, "definitions,", ths, "theorems put in;", len(P), "definitions of the patch not found", list(P)[:3])
