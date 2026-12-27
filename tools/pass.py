"""pass.py --exe EXPOUNDER --needed NEEDED --out DIR [--mode MODE] [--skip FILE] [--heap MB] [--rounds 2] [--same FILE] LIST NEWLIST

What a round of the level solver does not give, and derivations need: put between its modules and the level file (PASS of levels.sh).
LIST: the solved modules, <module>.sexp, in checking order. NEEDED: the names that the round solved for.
1. Proofs inside definitions become theorems of their own, <definition>._wp_<k> (EXPOUND_WRAP, --rounds times; SKIP: definitions left as they are).
2. The theorems between a constant at two levels, <name>._stage, that comparisons of levels ask for (EXPOUND_STAGE_NEED), with the
   proofs of stage_cardinal.py, put in by stage_merge.py; a second time, for what the theorems of the first time ask for.
3. A run without EXPOUND_STAGE_NEED: every comparison has its theorem now. Its failures are in DIR/check.tsv.
DIR gets exports/ (every module), needed.txt (NEEDED and the new names), and work/ with lists, logs and patches. NEWLIST: the modules of DIR.
A program that reaches its heap limit is followed by another one that takes the modules before as they are. No setting but those given
here is used: EXPOUND_... in the environment is taken away, but for EXPOUND_MODE. --mode: what the levels are for, no-universes or zfc
(EXPOUND_MODE, which levels.sh sets; no-universes without either)."""
import argparse, os, re, shutil, subprocess, sys, time
A = argparse.ArgumentParser()
for x in "exe needed out".split(): A.add_argument("--" + x, required=True)
A.add_argument("--skip"); A.add_argument("--same", default="same.txt"); A.add_argument("--rounds", type=int, default=2); A.add_argument("--heap", type=int, default=9000)
A.add_argument("--mode"); A.add_argument("list"); A.add_argument("newlist"); a = A.parse_args()
MODE = a.mode or os.environ.get("EXPOUND_MODE") or "no-universes"
if a.mode and os.environ.get("EXPOUND_MODE") not in (None, "", a.mode): sys.exit("--mode %s, and EXPOUND_MODE=%s" % (a.mode, os.environ["EXPOUND_MODE"]))
if MODE not in ("no-universes", "zfc"): sys.exit("mode %s: pass.py is for no-universes and zfc; Lean's own levels need no theorems between levels" % MODE)
here = os.path.dirname(os.path.abspath(__file__)); O = os.path.abspath(a.out).replace("\\", "/"); W = O + "/work"
if os.path.exists(O): sys.exit(O + " is there already")
os.makedirs(W); rd = lambda f: [l.strip() for l in open(f, encoding="utf-8-sig") if l.strip()]
def wr(f, ls):
    with open(f, "w", encoding="utf-8", newline="\n") as o: o.writelines(l + "\n" for l in ls)
E0 = {k: v for k, v in os.environ.items() if not k.startswith(("EXPOUND_", "MLCHECK_"))}
S = {"MODE": MODE, "CUM_SAME": "@" + os.path.abspath(a.same), "NODE_LIMIT": "40000000", "TEMP_LIMIT": "20000000", "STACK_MB": "1500", "THREADS": "1", "STOP_UNREAD": "1",
     "HEAP_MB": str(a.heap), "HEAP_STOP_MB": str(a.heap // 2), "HEAP_GATE_PCT": "85", "NEEDED": O + "/needed.txt", "THREAD_DIR": W}
if not os.path.exists(a.same): sys.exit("no " + a.same)
order = [re.sub(r"^trusted ", "", l) for l in rd(a.list)]; names = []; wr(O + "/needed.txt", rd(a.needed))
def add(ns): names.extend(ns); wr(O + "/needed.txt", dict.fromkeys(rd(a.needed) + names))
def run(tag, kind, own, **V):
    """the program over all modules, in parts; own: the setting with a file that each part writes. The parts' files, the failures"""
    at = k = 0; files = []; fail = []; tot = [0, 0, 0]
    while at < len(order):
        t = time.time(); f = "%s/%s.%d" % (W, tag, k); wr(f + ".lst", (("trusted " if i < at else kind) + p for i, p in enumerate(order)))
        env = {**E0, **{"EXPOUND_" + x: y for x, y in {**S, **V}.items()}, "EXPOUND_OUT": f + ".tsv"}
        if own: env["EXPOUND_" + own] = f + ".own"; files.append(f + ".own"); open(f + ".own", "wb").close()
        with open(f + ".log", "wb") as lg: rc = subprocess.run([a.exe, f + ".lst"], stdout=lg, stderr=subprocess.STDOUT, env=env).returncode
        log = open(f + ".log", encoding="utf-8", errors="replace").read(); m = re.search(r"^stopping before (.*): heap", log, re.M)
        q = re.search(r"^TOTAL: \d+ modules; (\d+) ok, (\d+) fail, (\d+) timeout.*", log, re.M)
        if not q or rc: sys.exit("%s.log: the program did not finish (exit %d)\n%s" % (f, rc, "\n".join(re.findall(r"^uncaught.*|^fatal: .*", log, re.M))))
        nxt = order.index(re.sub(r"^statements ", "", m[1].strip())) if m else len(order)
        if nxt <= at: sys.exit("no room for %s: a larger --heap" % order[at])
        fail += [l.rstrip("\n") for l in open(f + ".tsv", encoding="utf-8", errors="replace") if l[:2] in ("F\t", "T\t")]
        tot = [x + int(y) for x, y in zip(tot, q.groups())]; print("%s: modules %d to %d, %d s; %s" % (tag, at + 1, nxt, time.time() - t, q[0][:110]), flush=True)
        at = nxt; k += 1
    print("%s: %d ok, %d fail, %d timeouts" % (tag, *tot), flush=True); return files, fail
# 1
skip = set(rd(a.skip)) if a.skip else set()
for r in range(1, a.rounds + 1):
    files, _ = run("wrap%d" % r, "statements ", "WRAP", LAZY_TY="1", WHNF_MID="0", DECL_SECONDS="300", STAGE_NEED=W + "/wrap%d.need" % r)
    pat = W + "/wrap%d.patch" % r; on = True
    with open(pat, "wb") as o:
        for f in files:
            for l in open(f, "rb"):
                if l.startswith(b"D "): on = l[2:].rstrip(b"\n").decode() not in skip
                if on: o.write(l)
    E = "%s/w%d" % (O, r); wr(W + "/src.txt", order)
    subprocess.run([sys.executable, here + "/wrap.py", pat, E, "@" + W + "/src.txt"], check=True, env={**E0, "COPY": "1"})
    old = order; order = [E + "/" + os.path.basename(p) for p in order]; add(rd(E + "/wp.names")); os.replace(E + "/wp.names", W + "/wrap%d.names" % r)
    if r > 1: shutil.rmtree("%s/w%d" % (O, r - 1))
# 2
src = open(here + "/stage_merge.py", encoding="utf-8").read(); exec("import re\n" + src[src.index("D = re.compile"):src.index("groups = []")])   # its reader of export lines
def text(p, num):
    s = ""
    for x in p:
        t = x if isinstance(x, str) else num(x); s += (" " if s and s[-1] not in " (" and t != ")" else "") + t
    return s
for r in (1, 2):
    files, _ = run("stage%d" % r, "", "STAGE_NEED", KEEP_TERMS="0", DECL_SECONDS="60")
    off = {"L": 0, "E": 0}; seen = set(); nd = []   # each part numbers levels and terms from 0; a theorem that an earlier part asked for is left out
    for f in files:
        nl = ne = 0; aft = None; own = []
        for l in open(f, encoding="utf-8"):
            l = l.rstrip("\n")
            if l.startswith("(after "): aft = l; continue
            kind, n, p = refs(l); num = lambda x: str(x[1] + off[x[0]])
            if kind == "D":
                if p[0] not in seen: seen.add(p[0]); nd += [aft] + own + [text(p, num) + ")"]; own = []
                continue
            if kind == "L": nl = max(nl, n + 1)
            else: ne = max(ne, n + 1)
            own.append("(%s %d %s)" % (kind, n + off[kind], text(p, num).rstrip()))
        off = {"L": off["L"] + nl, "E": off["E"] + ne}
    need = W + "/stage%d.need" % r; wr(need, nd); print("stage%d: %d theorems asked for" % (r, len(seen)), flush=True)
    if not seen: break
    wr(W + "/src.txt", order); E = "%s/s%d" % (O, r)
    subprocess.run([sys.executable, here + "/stage_cardinal.py", need, need + ".c", W + "/src.txt"], check=True, env=E0)
    subprocess.run([sys.executable, here + "/stage_merge.py", need + ".c", W + "/src.txt", E, W + "/new.txt"], check=True, env=E0)
    order = rd(W + "/new.txt")
    add(re.sub(r"\\(.)", r"\1", m) for m in re.findall(r'^\((?:axiom|thm|def) "((?:[^"\\]|\\.)*)"', open(need + ".c", encoding="utf-8").read(), re.M))
os.makedirs(O + "/exports")
for p in order: shutil.copyfile(p, O + "/exports/" + os.path.basename(p))
for d in os.listdir(O):
    if re.fullmatch(r"[ws]\d", d): shutil.rmtree(O + "/" + d)
order = [O + "/exports/" + os.path.basename(p) for p in order]
# 3
_, fail = run("check", "", None, DECL_SECONDS="60"); wr(O + "/check.tsv", fail); wr(a.newlist, order)
print("%d new theorems (%d _wp_, %d _stage); %d declarations fail, %d of them by themselves" % (len(names), sum("._wp_" in n for n in names),
      sum(n.endswith("._stage") for n in names), len(fail), sum("unknown constant" not in l for l in fail)))
