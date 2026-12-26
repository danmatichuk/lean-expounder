"""slice.py LIST ROOTS OUT [WITHOUT]: the part of solved modules (LIST: MODULE.sexp, one a line, in checking order) that some declarations need.
ROOTS: lines "name", or "module M" for all declarations of a module, or "optional name" (no error if there is none).
WITHOUT: names, one a line, that are left out with all that depends on them (OUT/without.txt).
OUT gets x/MODULE.sexp, list (modules with a declaration that is needed) and needed.txt (the declarations' names).
A structure without its constructor in LIST, and what needs it, is reported: OUT/lack.tsv."""
import os, re, shutil, sys, time
lst, roots, out = sys.argv[1:4]; t0 = time.time()
S = r'"((?:[^"\\]|\\.)*)"'; KIND = "def|thm|opaque|axiom|ind|ctor|rec|quot"; D = re.compile(r'^\((%s) %s' % (KIND, S)); Q = re.compile(S)
files = [re.sub(r"^trusted ", "", l.strip()) for l in open(lst, encoding="utf-8-sig") if l.strip()]
mod = lambda f: re.sub(r"\.sexp$", "", os.path.basename(f))
where = {}; own = []
for i, f in enumerate(files):
    n = []
    with open(f, encoding="utf-8") as o:
        for l in o:
            if l[:3] in ("(E ", "(L "): continue
            m = D.match(l)
            if m:
                if m[2] in where: sys.exit("twice: " + m[2])
                where[m[2]] = (i, l); n.append(m[2])
            elif re.match(r"^\((%s) " % KIND, l): sys.exit("odd " + l[:200])
    own.append(n)
print(len(files), "modules,", len(where), "declarations, %d s" % (time.time() - t0), flush=True)
# equations that nothing names: of the implemented recursor X.rec, ImplAux.Iota.X.<constructor>; of an operation on Nat, ImplAux.NatOp.*
iota = {}
for n in where:
    if n.startswith("ImplAux.Iota."):
        x = n[13:].rsplit(".", 1)[0]
        while x and x + ".rec" not in where and x not in where: x = x.rpartition(".")[0]
        if not x: sys.exit("no recursor for " + n)
        iota.setdefault(x + ".rec" if x + ".rec" in where else x, []).append(n)
    elif n.startswith("ImplAux.NatOp."):
        x = n[14:]
        while x and x not in where: x = x.rpartition(".")[0]
        iota.setdefault(x or "Nat", []).append(n)
cache = {}
def terms(i):
    if i not in cache:
        E = {}
        with open(files[i], encoding="utf-8") as o:
            for l in o:
                if l.startswith("(E "):
                    r = l.rstrip()[1:-1].split(" ", 3); E[int(r[1])] = (r[2], r[3] if len(r) > 3 else "")
        cache[i] = E
    return cache[i]
esc = lambda n: re.sub(r'(["\\])', r"\\\1", n)
ARGS = {"app": 2, "lam": 2, "pi": 2, "let": 3}; LIT = {"natlit": ["Nat", "Nat.zero", "Nat.succ"], "strlit": ["String", "Char", "List", "Char.ofNat", "String.ofList", "String.mk"]}
seen = {}; use = {}
def deps(n):
    """constants of the declaration n; the terms of a module are read once per declaration that names them"""
    i, l = where[n]; k = D.match(l)[1]; E = terms(i); rest = l[D.match(l).end():]; r = set(x for x in Q.findall(rest) if x in where)
    m = re.match(r" \((?:%s ?)*\) ([\d ]+)" % S, rest); todo = []
    if m: todo = [int(v) for v in m[2].split()][:2 if k in ("def", "thm", "opaque") else 1]
    elif k != "quot": sys.exit("odd " + l[:200])
    if k in ("ind", "rec"):   # a recursor's rules are terms: every number is taken as one, too much rather than too little
        todo += [int(v) for v in re.findall(r"(?<![\w.\"])\d+", Q.sub("", rest))]
    done = set()
    while todo:
        t = todo.pop()
        if t in done or t not in E: continue
        done.add(t); q, a = E[t]
        if q == "const": r.add(Q.match(a)[1])
        elif q == "proj": r.add(Q.match(a)[1]); todo.append(int(a.rsplit(" ", 1)[1]))
        elif q in ARGS: todo += [int(v) for v in a.split()[:ARGS[q]]]
        elif q in LIT: r.update(x for x in LIT[q] if x in where)
    if k == "ind" and n + ".rec" in where: r.add(n + ".rec")
    r.update(iota.get(n, ()))
    return r
start = []; opt = set()
for l in open(roots, encoding="utf-8"):
    l = l.strip()
    if not l: continue
    if l.startswith("module "):
        i = [j for j, f in enumerate(files) if re.sub(r"\.impl$", "", mod(f)) == l[7:]]
        if len(i) != 1: sys.exit("no " + l)
        start += own[i[0]]; continue
    o = l.startswith("optional "); n = esc(l[9:] if o else l)
    if n in where: start.append(n)
    elif not o: sys.exit("no declaration " + n)
start += [n for n, (i, l) in where.items() if l.startswith("(quot ")]
lack = {}; todo = list(start); need = set(start); users = {}
while todo:
    # by module, so that few modules are read twice
    todo.sort(key=lambda n: where[n][0]); n = todo.pop(); i = where[n][0]
    for x in [j for j in cache if j > i + 3]: del cache[x]
    for x in deps(n):
        users.setdefault(x, []).append(n)
        if x not in where: lack.setdefault(x, []).append(n)
        elif x not in need: need.add(x); todo.append(x); use[x] = n
if len(sys.argv) > 4:
    bad = [esc(l.strip()) for l in open(sys.argv[4], encoding="utf-8") if l.strip()]; bad = [n for n in bad if n in need]; out_ = set(bad); todo = list(bad)
    while todo:
        for x in users.get(todo.pop(), ()):
            if x not in out_: out_.add(x); todo.append(x)
    need -= out_; lack = {x: [n for n in u if n in need] for x, u in lack.items()}; lack = {x: u for x, u in lack.items() if u}
    # what only the declarations left out used goes too: needed again from the roots that stay
    keep = set(n for n in start if n in need); back = {}
    for x, u in users.items():
        for n in u: back.setdefault(n, []).append(x)
    todo = list(keep)
    while todo:
        for x in back.get(todo.pop(), ()):
            if x in where and x not in keep: keep.add(x); todo.append(x)
    need = keep
    os.makedirs(out, exist_ok=True); open(out + "/without.txt", "w", encoding="utf-8", newline="\n").writelines(l + "\n" for l in sorted(out_))
    print(len(bad), "left out by name,", len(out_), "with what depends on them", flush=True)
print(len(need), "declarations needed, %d s" % (time.time() - t0), flush=True)
shutil.rmtree(out + "/x", ignore_errors=True); os.makedirs(out + "/x"); O = os.path.abspath(out).replace("\\", "/"); new = []; names = []; ANY = re.compile(r"^\([a-z]\w+ " + S)
for i, f in enumerate(files):
    if not any(n in need for n in own[i]): continue
    p = O + "/x/" + os.path.basename(f); new.append(p); names += [re.sub(r"\\(.)", r"\1", n) for n in own[i] if n in need]
    with open(p, "w", encoding="utf-8", newline="\n") as w, open(f, encoding="utf-8") as o:
        for l in o:
            if l[:3] in ("(E ", "(L "): w.write(l); continue
            m = ANY.match(l)
            if not m or m[1] in need or m[1] not in where: w.write(l)
for f, x in (("list", new), ("needed.txt", names)): open(O + "/" + f, "w", encoding="utf-8", newline="\n").writelines(l + "\n" for l in x)
with open(O + "/lack.tsv", "w", encoding="utf-8", newline="\n") as w:
    for x, u in lack.items(): w.write("%s\tconstant\t%s\n" % (x, " ".join(u[:5])))
    for n in need:
        l = where[n][1]
        if l.startswith("(ind "):
            c = [x for x in Q.findall(l.rsplit("(", 1)[1]) if x not in where]
            if c: w.write("%s\tconstructor\t%s\n" % (n, " ".join(c)))
print(len(new), "modules; without a declaration: %d, see lack.tsv; %d s" % (len(lack), time.time() - t0))
