"""derivs.py --exe EXPOUNDER --list LIST --out DIR [--mode MODE] [--levels FILE] [--theorems FILE | --needed FILE] [--facts TSV] [--parts N] [--jobs J] [--heap MB] [--stop MB] [--same FILE] [--split TEXT] [--final FILE] [--checkers DIR] [--scan PROGRAM] [--bounds PROGRAM]

The derivations of a whole proof, in parts, with the settings of the merged proof's.
--mode: what the levels are for, lean, no-universes or zfc (EXPOUND_MODE; no-universes without either). The level file must be of its rule; one
that does not say its rule needs --mode. The modules of a .sexp list say none. DIR is for one mode only.
LIST: PROOF.ndjson#MODULE (with --levels PROOF.levels.ndjson) or MODULE.sexp, one a line, in checking order. The level file must have the
._stage theorems (tools/pass.py): no comparison of levels is taken without its theorem here.
--theorems: only what these need is read (EXPOUND_THEOREMS=@FILE: a name a line, "module NAME" for its theorems, "optional NAME" for one that need not be there); --needed: the names of the list (EXPOUND_NEEDED).
--split NEW=MODULE:NAME,..: these declarations as a module of their own before MODULE (EXPOUND_SPLIT); DIR/list is LIST with it.
--parts: the modules are cut into N runs of about the same number of facts (--facts, a table "module, facts" of an earlier set), J at a
time. A run takes the modules before its own as they are. When its heap is past --stop MB it ends before the next module and is followed by another.
A module where a declaration reached the heap limit starts a new run; if it did already, it gets more, up to --most MB.
DIR/derivs/MODULE.deriv for every module (X for a module X.impl, which the solver's input can add; X and X.impl together are refused), and sources.sha256; DIR/work: lists, logs. DIR/failures.tsv: what failed. Runs that are
complete are not made again: start the same command again after a stop.
A set is called complete, with exit code 0, only if the checkers can read it: nothing failed that is needed (with --needed, nothing of that
list), and derivs_check.py finds nothing wrong, which looks at each run's derivations when it ends and at all of them at the end. Else the
declarations are named and the exit code is 1. --final: a list of names
that the set must have, those that the final theories in Isabelle use (tools/theory_names.py). --checkers: the folder Semantic of Leanabelle; what the checkers' own code uses must be in the set, and early enough. A line in a log that is not one of those known to be harmless (HARMLESS below, docs/run.md) counts as wrong.
In mode zfc the bounds of the levels are written too, DIR/derivs/MODULE.bnd, which the checkers of the model in plain HOL read (tools/bounds.c); a
file bounds.extra that they need there is taken. --scan, --bounds: these programs, else those beside the expounder."""
import argparse, concurrent.futures, os, re, shutil, subprocess, sys, threading, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); import derivs_check as check
A = argparse.ArgumentParser()
for x in "exe list out".split(): A.add_argument("--" + x, required=True)
for x in "mode levels theorems needed facts scan bounds final checkers".split(): A.add_argument("--" + x)
A.add_argument("--split"); A.add_argument("--same", default="same.txt"); A.add_argument("--parts", type=int, default=24); A.add_argument("--jobs", type=int, default=2)
A.add_argument("--heap", type=int, default=12000); A.add_argument("--stop", type=int, default=9000); A.add_argument("--most", type=int, default=24000); A.add_argument("--seconds", type=int, default=600); a = A.parse_args(); a.exe = os.path.abspath(a.exe)
SCAN = check.program(a.scan, a.exe); BOUNDS = check.program(a.bounds, a.exe, "bounds"); sys.stdout.reconfigure(encoding="utf-8")
if a.theorems and a.needed: sys.exit("--theorems or --needed, not both")
MODE = a.mode or os.environ.get("EXPOUND_MODE") or "no-universes"
if a.mode and os.environ.get("EXPOUND_MODE") not in (None, "", a.mode): sys.exit("--mode %s, and EXPOUND_MODE=%s" % (a.mode, os.environ["EXPOUND_MODE"]))
if MODE not in ("lean", "no-universes", "zfc"): sys.exit("no such mode: " + MODE)
ab = lambda p: os.path.abspath(p).replace("\\", "/"); O = ab(a.out); W = O + "/work"; os.makedirs(W, exist_ok=True); os.makedirs(O + "/derivs", exist_ok=True)
for f in (a.same, a.levels, a.theorems, a.needed, a.facts, a.final, a.checkers):
    if f and not os.path.exists(f): sys.exit("no " + f)
if a.levels and MODE != a.mode and not os.environ.get("EXPOUND_MODE"):
    with open(a.levels, encoding="utf-8") as i:
        if '"rule":{' not in i.readline(): sys.exit(a.levels + " does not say which rule its levels are for: name the mode with --mode")
was = open(W + "/mode").read() if os.path.exists(W + "/mode") else "none that it says" if any(x.endswith(".done") for x in os.listdir(W)) else MODE
if was != MODE: sys.exit("%s has derivations of another mode: %s, not %s" % (O, was, MODE))
with open(W + "/mode", "w") as o: o.write(MODE)
order = [l.strip() for l in open(a.list, encoding="utf-8-sig") if l.strip()]
if a.split:
    new, old = re.split("[=:]", a.split)[:2]; at = [i for i, l in enumerate(order) if l.endswith("#" + old)]
    if len(at) != 1: sys.exit("--split: the list has no line #" + old)
    order.insert(at[0], order[at[0]][:-len(old)] + new)
open(O + "/list", "w", encoding="utf-8", newline="\n").writelines(l + "\n" for l in order)
name, plain = check.name, check.plain; raw = [name(p) for p in order]; mods = [plain(m) for m in raw]
if len(set(mods)) != len(mods): sys.exit("a module is twice in the list")
S = {"MODE": MODE, "CUM_SAME": "@" + ab(a.same), "DERIVATION_FORGET": "1", "DERIVATION_INFER": "1", "LAZY_TY": "1", "STACK_MB": "1500", "NODE_LIMIT": "40000000",
     "TEMP_LIMIT": "20000000", "DECL_SECONDS": str(a.seconds), "THREADS": "1", "OVERLAP": "0", "HEAP_MB": str(a.heap), "HEAP_STOP_MB": str(a.stop),
     "HEAP_GATE_PCT": "85", "STOP_UNREAD": "1", "THREAD_DIR": W}
if a.split: S["SPLIT"] = a.split
if a.levels: S["LEVELS"] = ab(a.levels)
if a.theorems: S["THEOREMS"] = "@" + ab(a.theorems)
if a.needed: S["NEEDED"] = ab(a.needed)
if any("#" in os.path.basename(p) for p in order): S["IMPLEMENTATIONS"] = "1"
E0 = {k: v for k, v in list(os.environ.items()) if not k.startswith(("EXPOUND_", "MLCHECK_"))}
facts = {}
if a.facts:
    for l in open(a.facts, encoding="utf-8"):
        r = l.rstrip("\n").split("\t")
        if len(r) > 1 and r[1].isdigit(): facts[r[0]] = int(r[1])
cost = [facts.get(m, 3000) + 3000 for m in mods]; cuts = [0]; c = 0
for i, x in enumerate(cost):
    if len(cuts) < a.parts and c >= len(cuts) * sum(cost) / a.parts and i > cuts[-1]: cuts.append(i)
    c += x
cuts.append(len(order)); lock = threading.Lock(); stop = threading.Event()
def say(*x):
    with lock: print(time.strftime("%H:%M:%S"), *x, flush=True)
# what the expounder's logs say, and why it is no error here. Anything else is
HARMLESS = [re.compile("(?:" + x + ")") for x in (
    r"\S.*: \d+ decls, \d+ ok, ", r"TOTAL: ", r"stopping before ", r"  cache |\[mem\]|\[ids\]|    \[threads\]|overlap: |$",      # counts and memory; F, T and what is only trusted are looked at in the table
    r".*: \d+ declarations (?:in \d+ modules, |named by EXPOUND_THEOREMS need |of .* in a module before it, |replaced, )",                 # what was read
    r".*: \d+ declarations of the export left out, they do not fit these levels$", r"    \d+ inductive types left out, EXPOUND_NEEDED", r".*: \d+ of the optional names are not there$",      # a declaration that needs one fails
    r"    .*: (?:FAIL |TIMEOUT|ok \(|trusted \()", r"    \[heap limit\] declaration stopped ", r"    \[big nat\] ",                             # in the table as F or T, or slow
    r"    .*: stopped at the (?:heap|node|time) limit after .*, checked again alone$", r"    .*: failed, then checked after the caches were dropped: ",   # the second check is a whole one
    r"    \[derivation\] no fact for ", r"derivation: ",                    # asked for without a reason: a declaration that rests on one fails
    r"    .*: no rule \(", r"    rule .*: (?:not applied: |the left side differs: )", r"equations of implemented recursors: ", r"    .*: no theorem for its levels$")]   # an equation not used: it can only make a check fail
def odd(f, at, nxt):
    """what a run's log and table have against it besides failures"""
    r = ["%s.log: %s" % (f, l) for l in open(f + ".log", encoding="utf-8", errors="replace").read().splitlines() if not any(h.match(l) for h in HARMLESS)]
    own = set(raw[at:nxt])
    for l in open(f + ".tsv", encoding="utf-8", errors="replace"):
        x = l.rstrip("\n").split("\t")
        if x[0] == "M" and x[1] in own:
            if int(x[7]): r.append("%s: %s theorems taken by their statement only" % (x[1], x[7]))
            if int(x[6]) > 4: r.append("%s: %s declarations taken unchecked, more than the four constants of Quot" % (x[1], x[6]))
    return r
def full(log):
    """the modules with a declaration that was stopped at the heap limit"""
    r = set(); hit = False
    for l in log.split("\n"):
        if "[heap limit] declaration stopped" in l: hit = True
        m = re.match(r"(\S.*): \d+ decls, \d+ ok, \d+ fail, (\d+) timeout", l)
        if m:
            if hit and int(m[2]): r.add(m[1])
            hit = False
    return r
def part(k):
    at, end = cuts[k], cuts[k + 1]; j = 0; heap = a.heap   # larger for a module that alone needs more
    while at < end:
        f = "%s/p%d.%d" % (W, k + 1, j); d = f + ".derivs"
        if not os.path.exists(f + ".done"):
            if stop.is_set(): return
            shutil.rmtree(d, ignore_errors=True); os.makedirs(d); t = time.time()
            with open(f + ".lst", "w", encoding="utf-8", newline="\n") as o: o.writelines(("trusted " if i < at else "") + order[i] + "\n" for i in range(end))
            env = {**E0, **{"EXPOUND_" + x: y for x, y in S.items()}, "EXPOUND_HEAP_MB": str(heap), "EXPOUND_DERIVATION_DIR": d, "EXPOUND_OUT": f + ".tsv"}
            with open(f + ".log", "wb") as lg: rc = subprocess.run([a.exe, f + ".lst"], stdout=lg, stderr=subprocess.STDOUT, env=env).returncode
            log = open(f + ".log", encoding="utf-8", errors="replace").read(); m = re.search(r"^stopping before (.*): heap", log, re.M); q = re.search(r"^TOTAL: .*", log, re.M)
            nxt = order.index(m[1].strip()) if m else end
            if rc or not q or nxt <= at:
                stop.set(); say("part %d stopped: %s" % (k + 1, "no room for %s: a larger --stop and --heap" % mods[at] if q and not rc else "exit %d, see %s.log\n%s" % (rc, f, "\n".join(re.findall(r"^uncaught.*|^fatal: .*|^  module .*: reader failure .*", log, re.M))))); return
            one = [l for l in open(f + ".tsv", encoding="utf-8", errors="replace") if l[:2] in ("F\t", "T\t")]; c = re.match(r"TOTAL: \d+ modules; \d+ ok, (\d+) fail, (\d+) timeout", q[0])
            if [sum(l[0] == x for l in one) for x in "FT"] != [int(y) for y in c.groups()]: stop.set(); say("part %d stopped: %s.tsv: not the failures that the log counts" % (k + 1, f)); return
            # the first module where a declaration was stopped at the heap limit: it starts a new run, or if it did already, gets more
            hl = [i for i in range(at, nxt) if raw[i] in full(log)]
            if hl and hl[0] == at:
                if heap >= a.most: stop.set(); say("part %d stopped: %s needs more than %d MB" % (k + 1, mods[at], heap)); return
                heap = min(heap * 8 // 5, a.most); say("part %d: %s again with %d MB" % (k + 1, mods[at], heap)); continue
            if hl:
                nxt = hl[0]; later = set(raw[nxt:end]); say("part %d: a new run from %s, which reached the heap limit" % (k + 1, mods[nxt]))
                for x in later:
                    if os.path.exists(d + "/" + x + ".deriv"): os.remove(d + "/" + x + ".deriv")
                ls = [l for l in open(f + ".tsv", encoding="utf-8", errors="replace") if l.split("\t")[1:2] == [] or l.split("\t")[1] not in later]
                open(f + ".tsv", "w", encoding="utf-8", newline="\n").writelines(ls)
            lack = [x for x in raw[at:nxt] if not os.path.exists(d + "/" + x + ".deriv")]
            if lack: stop.set(); say("part %d stopped: no derivation of %s" % (k + 1, lack[:3])); return
            check.scan(SCAN, f, [d + "/" + x + ".deriv" for x in raw[at:nxt]]); wrong = check.each([f]) + odd(f, at, nxt)
            if wrong: stop.set(); say("part %d stopped: the checkers would refuse this" % (k + 1)); check.show(wrong); return
            open(f + ".done", "w").write(str(nxt)); say("part %d: modules %d to %d, %d s; %s" % (k + 1, at + 1, nxt, time.time() - t, q[0][:100]))
        at = int(open(f + ".done").read()); j += 1; heap = a.heap
with concurrent.futures.ThreadPoolExecutor(a.jobs) as ex: list(ex.map(part, range(len(cuts) - 1)))
if stop.is_set(): sys.exit("not complete")
done = sorted(x[:-5] for x in os.listdir(W) if x.endswith(".done"))
fail = {}; tot = [0, 0]; src = None      # a part reads modules of the earlier ones again: a failure counts once
for f in done:
    f = W + "/" + f
    for l in open(f + ".tsv", encoding="utf-8", errors="replace"):
        if l[:2] in ("F\t", "T\t") and tuple(l.split("\t")[1:3]) not in fail: fail[tuple(l.split("\t")[1:3])] = l; tot["FT".index(l[0])] += 1
    if not os.path.isdir(f + ".derivs"): continue
    for x in os.listdir(f + ".derivs"):
        p = f + ".derivs/" + x
        if x == "sources.sha256":
            s = open(p, "rb").read()
            if src not in (None, s): sys.exit(f + ": written from other sources than the runs before")
            src = s
        os.replace(p, O + "/derivs/" + (plain(x[:-6]) + ".deriv" if x.endswith(".deriv") else x))
    os.rmdir(f + ".derivs")
open(O + "/failures.tsv", "w", encoding="utf-8", newline="\n").writelines(fail.values())
have = sum(os.path.exists("%s/derivs/%s.deriv" % (O, m)) for m in mods); print("%d of %d modules; %d fail, %d timeouts" % (have, len(mods), *tot))
# a run of an earlier version has no tables
for f in done:
    if not all(os.path.exists("%s/%s.%s.tsv" % (W, f, x)) for x in check.KINDS):
        own = [plain(name(l.strip())) for l in open(W + "/" + f + ".lst", encoding="utf-8") if not l.startswith("trusted ")]; end = int(open(W + "/" + f + ".done").read())
        check.scan(SCAN, W + "/" + f, ["%s/derivs/%s.deriv" % (O, m) for m in own if mods.index(m) < end])
tables = [W + "/" + f for f in done]; bad = check.each(tables); more, home = check.together(O + "/derivs", mods, tables, check.rule(a.exe, MODE)); bad += more
if MODE == "zfc" and not bad:
    with open(O + "/derivs/bounds.lst", "w", encoding="utf-8", newline="\n") as o: o.writelines(m + "\n" for m in mods)
    p = subprocess.run([BOUNDS, O + "/derivs"], stdout=subprocess.PIPE, stderr=subprocess.STDOUT); out = p.stdout.decode("utf-8", "replace"); open(W + "/bounds.log", "w", encoding="utf-8").write(out)
    if p.returncode: bad += ["bounds: " + l.strip() for l in out.splitlines()] or ["bounds: exit %d" % p.returncode]
    else: print("bounds of the levels: " + out.splitlines()[0]); bad += check.bounds(O + "/derivs", mods, home, check.rule(a.exe, MODE))
if a.final: bad += check.final(a.final, home)
if a.checkers: bad += check.checkers(a.checkers, mods, tables)
need = {l.rstrip("\r\n") for l in open(a.needed, encoding="utf-8")} if a.needed else None
lost = [l.rstrip("\n").split("\t") for k, l in fail.items() if need is None or k[1] in need]
if need is not None and len(fail) > len(lost): print("%d of the failures are not in %s" % (len(fail) - len(lost), a.needed))
if lost: print("no derivation, and needed:"); check.show(["%s: %s: %s" % (r[1], r[2], (r[4] if len(r) > 4 else "") or "stopped at a limit") for r in lost])
if bad: print("the checkers would refuse this set:"); check.show(bad)
if lost or bad: sys.exit("not complete: %d needed declarations without a derivation, %d problems" % (len(lost), len(bad)))
print("complete: every step has its reason, every constant is declared before its use" + "".join("\nnot looked at: whether %s in Isabelle %s (%s, docs/run.md)" % w for w, x in ((("the final theories", "have what they need", "--final"), a.final), (("the checkers", "have what their own code uses", "--checkers"), a.checkers)) if not x and MODE != "lean"))
