"""derivs_check.py --derivs DIR --list LIST [--scan PROGRAM] [--mode MODE --exe EXPOUNDER] [--final FILE] [--checkers DIR] [--jobs J] [--tables PREFIX]

Whether the checkers in Isabelle can read a set of derivations: what sem_derivs.py of Leanabelle refuses, from the tables of src/scan.c.
derivs.py does this at its end; by itself for a set that is there already. DIR/MODULE.deriv; LIST as for derivs.py, in checking order. Checked:
- each module has a derivation, the folder no other, and each is whole;
- no step without a reason (the rule "missing"), and none by a rule that the kernel's replay does not have or for a term it has none for;
- each structure has its constructor, no declaration rests on itself or a later one, no variable can be taken for another (PREFIX.wrong.tsv);
- no declaration is in two modules, and each constant that a derivation names is declared in its module or an earlier one;
- all name the same rule for the levels, with --mode that mode's; with --mode zfc, each has its bounds (tools/bounds.c), with the same rule and declarations;
- with --final, the declarations that the final theories need are there: FILE has their names, a line each, from tools/theory_names.py;
- with --checkers, the folder Semantic of Leanabelle: what the checkers' own code uses is there and early enough (tools/checker_names.py reads it from their sources).
Exit code 1, and a line for each failure with the module and the declaration, if one of these does not hold."""
import argparse, concurrent.futures, os, re, subprocess, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); import checker_names

name = lambda p: p.rsplit("#", 1)[1] if "#" in os.path.basename(p) else re.sub(r"\.sexp$", "", os.path.basename(p))   # as the expounder names the derivation
plain = lambda m: re.sub(r"\.impl$", "", m)
KINDS = ("mod", "decl", "wrong", "gap", "const", "said")
COUNTS = (("steps without a reason", 10, "missing"), ("steps by a rule that the checkers do not have", 9, "no rule"), ("typings of a projection or let that the kernel has no rule for", 6, "infer"),
  ("steps of a recursor that the model does not have", 7, "iota"), ("steps of an operation on Nat that the checkers do not have", 8, "nat"))

def scan(program, prefix, files):
    """the tables PREFIX.KIND.tsv for these derivations; what the program says against them"""
    with open(prefix + ".files", "w", encoding="utf-8", newline="\n") as o: o.writelines(f + "\n" for f in files)
    e = {k: v for k, v in os.environ.items() if k not in ("CONSTS", "NOPROOFVALUE", "DERIVATIONS_ONLY")}
    ps = [subprocess.Popen([program, prefix, prefix + ".files"], env=x, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE) for x in (e, {**e, "CONSTS": "1"})]
    errs = [p.communicate()[1].decode("utf-8", "replace") for p in ps]
    if any(p.returncode for p in ps): sys.exit("%s: exit %s\n%s" % (program, [p.returncode for p in ps], "".join(errs)[:2000]))
    with open(prefix + ".said.tsv", "w", encoding="utf-8", newline="\n") as o: o.writelines("scan\t%s\n" % l for l in dict.fromkeys("".join(errs).splitlines()) if l.strip())

def rows(prefixes, kind):
    for p in prefixes:
        with open("%s.%s.tsv" % (p, kind), encoding="utf-8", errors="replace") as i:
            for l in i:
                r = l.rstrip("\n").split("\t")
                if r[0] != "module": yield r

def each(prefixes, only=None):
    """what is wrong with single derivations"""
    bad, gap = [], {}
    for r in rows(prefixes, "gap"):
        if len(r) > 4: gap.setdefault((plain(r[0]), r[1]), []).append("fact %s, of %s" % (r[2], r[4] or "?"))
    for r in rows(prefixes, "mod"):
        if len(r) < 13: bad.append("%s: %s" % (r[0], r[-1]))
        else: bad += ["%s: %s %s (%s)" % (r[0], r[c], what, "; ".join(gap.get((plain(r[0]), k), [])[:3])) for what, c, k in COUNTS if int(r[c])]
    return bad + ["scan: " + r[1] for r in rows(prefixes, "said")] + ["%s: %s: %s" % tuple(r[:3]) for r in rows(prefixes, "wrong")]

def rule(exe, mode):
    """the entry that derivations of the mode have, as the table says it"""
    for l in subprocess.run([exe, "--modes"], stdout=subprocess.PIPE).stdout.decode().splitlines():
        r = l.split()
        if len(r) == 3 and r[0] == mode: return "%s %s" % (r[1], r[2])
    sys.exit("%s --modes does not know %s" % (exe, mode))

def together(derivs, mods, prefixes, entry=None):
    """what is wrong with the set as a whole; the names it declares"""
    bad, place = [], {m: i for i, m in enumerate(mods)}
    if len(place) != len(mods): bad.append("a module is twice in the list")
    there = {f[:-6] for f in os.listdir(derivs) if f.endswith(".deriv")}
    bad += ["%s: no derivation" % m for m in mods if m not in there] + ["%s: a derivation that is not in the list" % m for m in sorted(there - set(mods))]
    scanned, rules = set(), {}
    for r in rows(prefixes, "mod"):
        m = plain(r[0]); scanned.add(m)
        if len(r) >= 13:
            rules.setdefault(r[12], []).append(m)
            if m in there and os.path.getsize("%s/%s.deriv" % (derivs, m)) != int(r[1]): bad.append("%s: the derivation has another size than when it was scanned" % m)
    bad += ["%s: not scanned" % m for m in mods if m in there and m not in scanned]
    if entry is not None: bad += ["%s and %d more: the rule for the levels is %s, not %s" % (v[0], len(v) - 1, k, entry) for k, v in rules.items() if k != entry]
    elif len(rules) > 1: bad.append("more than one rule for the levels: " + "; ".join("%s (%d modules, %s)" % (k, len(v), v[0]) for k, v in rules.items()))
    home = {}
    for r in rows(prefixes, "decl"):
        m, c = plain(r[0]), re.sub(r"\\(.)", r"\1", r[1])
        if c in home: bad.append("%s: declared in %s and in %s" % (c, home[c], m))
        home[c] = m
    last, seen, named = None, set(), False
    for r in rows(prefixes, "const"):
        m, c = plain(r[0]), r[1]
        if m != last: last, seen = m, set()
        if c in seen: continue
        seen.add(c); named = True; h = home.get(c)
        if h is None: bad.append("%s: names %s, which no module declares" % (m, c))
        elif place.get(h, -1) > place.get(m, len(mods)): bad.append("%s: names %s of the later module %s" % (m, c, h))
    if home and not named: bad.append("no constants in the scan's tables")
    return bad, home

def bounds(derivs, mods, home, entry):
    """what is wrong with the files MODULE.bnd"""
    bad, of = [], {}
    for c, m in home.items(): of.setdefault(m, set()).add(c)
    for m in mods:
        try: ls = open("%s/%s.bnd" % (derivs, m), encoding="utf-8").read().splitlines()
        except FileNotFoundError: bad.append("%s: no bounds of the levels (%s.bnd)" % (m, m)); continue
        first = '(m "%s" %s)' % tuple(entry.split())
        if ls[:1] != [first]: bad.append("%s.bnd: its first line is not %s" % (m, first)); continue
        names = [re.sub(r"\\(.)", r"\1", re.match(r'\(b "((?:[^"\\]|\\.)*)" \d', l)[1]) if l.startswith('(b "') else l for l in ls[1:]]
        if len(names) != len(set(names)) or set(names) != of.get(m, set()): bad.append("%s.bnd: not the declarations of the derivation: %s" % (m, sorted(set(names) ^ of.get(m, set()))[:3]))
    return bad

def final(path, home):
    """what the final theories need (tools/theory_names.py: a name a line) and the set does not have"""
    want = [l.strip() for l in open(path, encoding="utf-8-sig") if l.strip()]
    if not want: return ["%s names nothing" % path]
    lost = [c for c in want if c not in home]
    return ["the final theories need %d declarations that the set does not have (are they among the roots?): %s" % (len(lost), ", ".join(lost))] if lost else []

def checkers(folder, mods, prefixes):
    """what the checkers' own code uses (tools/checker_names.py) and the set does not have, or has too late"""
    t = checker_names.read(folder); bad, of, at, mod = [], {m: i for i, m in enumerate(mods)}, {}, {}
    for r in rows(prefixes, "decl"): m, c = plain(r[0]), re.sub(r"\\(.)", r"\1", r[1]); mod[c] = m; at[c] = (of.get(m, len(mods)), len(at))   # the table has a module's declarations in their order
    for x, ys in t.needs.items():
        for y, why in ys.items() if x in at else ():
            if y not in at: bad.append("%s: %s needs %s, which the set does not have (%s)" % (mod[x], x, y, why))
            elif at[y] > at[x]: bad.append("%s: %s needs %s before it, which comes after it, in %s (%s)" % (mod[x], x, y, mod[y], why))
    used = {}
    for r in rows(prefixes, "const"):
        if len(r) > 2: used.setdefault((r[2], r[1]), []).append(plain(r[0]))
    for (how, x), ms in used.items():
        m = min(ms, key=lambda m: of.get(m, len(mods)))
        for y in (t.numerals + t.nat[x] if x in t.nat else ["the operation %s in natops of sem_cert.ML" % x]) if how == "nat" else ():
            if y not in at: bad.append("%s: computing with %s needs %s, which the set does not have" % (m, x, y))
            elif at[y][0] > of.get(m, -1): bad.append("%s: computing with %s needs %s, which comes later, in %s" % (m, x, y, mod[y]))
        if how == "grows" and not any(x in s.grows for s in t.steps): bad.append("%s: %s at two levels as a part of itself: the checkers prove that of %s only" % (m, x, ", ".join(g for s in t.steps for g in s.grows)))
    for s in t.steps:
        l = at.get(s.last)
        for y in s.needs if l else ():
            if y not in at: bad.append("%s: after the module with %s the checkers need %s, which the set does not have" % (mod[s.last], s.last, y))
            elif at[y][0] > l[0]: bad.append("%s: after the module with %s the checkers need %s, which comes later, in %s (--split of derivs.py: both in one module)" % (mod[s.last], s.last, y, mod[y]))
        for y, m in [(y, mod[y]) for y in s.users if y in at] + [(x, m) for (how, x), ms in used.items() if how == "grows" and x in s.grows for m in ms]:
            if not l: bad.append("%s: %s needs what the checkers prove from %s, which the set does not have" % (m, y, s.last))
            elif of.get(m, len(mods)) <= l[0]: bad.append("%s: %s needs what the checkers prove after the module with %s, and that is %s (--split of derivs.py: a module of its own, before this one)" % (m, y, s.last, mod[s.last]))
    heads = {c.split(".")[0] for c in at}
    bad += ["the checkers' sources name %s (%s) in a place that tools/checker_names.py does not know" % x for x in t.unknown.items() if len(x[0]) > 1 and (x[0] in at or "." in x[0] and x[0].split(".")[0] in heads)]
    return bad

def show(bad, most=40):
    print("\n".join(bad[:most]) + ("\nand %d more" % (len(bad) - most) if len(bad) > most else ""), flush=True)

def program(given, exe=None, x="scan"):
    """scan or bounds, which build.sh puts beside the expounder"""
    here = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..")
    for p in [given] if given else ([os.path.join(os.path.dirname(os.path.abspath(exe)), x + ".exe")] if exe else []) + [os.path.join(here, x + ".exe"), os.path.join(here, x)]:
        if os.path.exists(p): return os.path.abspath(p)
    sys.exit("no program %s: build.sh builds it, --%s names it" % (x, x))

if __name__ == "__main__":
    A = argparse.ArgumentParser(); [A.add_argument("--" + x, required=x in ("derivs", "list")) for x in "derivs list scan exe mode tables final checkers".split()]; A.add_argument("--jobs", type=int, default=2); a = A.parse_args(); a.exe = a.exe and os.path.abspath(a.exe)
    if a.mode and not a.exe: sys.exit("--mode needs --exe")
    sys.stdout.reconfigure(encoding="utf-8")
    mods = [plain(name(l.strip())) for l in open(a.list, encoding="utf-8-sig") if l.strip() and not l.startswith("trusted ")]
    files = ["%s/%s.deriv" % (os.path.abspath(a.derivs).replace("\\", "/"), m) for m in mods]; files = [f for f in files if os.path.exists(f)]
    t = a.tables or os.path.abspath(a.derivs) + ".scan"; x = program(a.scan, a.exe); parts = [files[k::a.jobs] for k in range(a.jobs)]; pre = ["%s%d" % (t, k) for k in range(a.jobs)]
    with concurrent.futures.ThreadPoolExecutor(a.jobs) as ex: list(ex.map(lambda k: scan(x, pre[k], parts[k]), range(a.jobs)))
    entry = rule(a.exe, a.mode) if a.mode else None; bad, home = together(a.derivs, mods, pre, entry); bad = each(pre) + bad + (bounds(a.derivs, mods, home, entry) if a.mode == "zfc" else []) + (final(a.final, home) if a.final else []) + (checkers(a.checkers, mods, pre) if a.checkers else [])
    if bad: show(bad); sys.exit("%d problems: the checkers would refuse this set" % len(bad))
    print("%d modules: complete, in order, each step with its reason%s" % (len(mods), "".join("; not looked at: " + w for w, x in (("what the final theories need (--final)", a.final), ("what the checkers' own code needs (--checkers)", a.checkers)) if not x)))
