"""The declarations of Lean that the checkers' own code uses without a derivation naming them, and what it asks of their order, from its sources: the folder
Semantic of Leanabelle. Used by derivs_check.py (--checkers). By itself: checker_names.py SEMANTIC prints what it has read.

Read are the tables, by their ML names; one that is not found is an error: the sources have changed, and this program with them.
- hand (sem_module.ML): the proofs written by hand, of primitives, of propext and Classical.choice, of Quot's axioms and of the theorems between levels. Each names the constants whose
  definitions it unfolds: these come before it;
- prim_deps, rule_specs, zrule_specs (Code/sc_module.ML): what the value or the equation of a primitive or a recursor names;
- natops (sem_cert.ML), has_nat (Code/sc_module.ML): the theorems, operations and constants with which a module can compute on numerals;
- needs, last, add_growing, store_thm (sem_card.ML): between two modules, after the one with the theorem last, it proves that a type grows with its level, from the declarations needs.
  They are in that module or before it; what uses the outcome is in a later one.
A name in quotes anywhere else in the sources is reported (unknown), so that a new place does not go unnoticed."""
import collections, glob, os, re, sys
STR = re.compile(r'"((?:[^"\\\n]|\\.)*)"')
Tables = collections.namedtuple("Tables", "needs nat numerals steps unknown")
Step = collections.namedtuple("Step", "last needs grows proved users")

def comments_out(s):
    """without comments, which nest; the texts in quotes stay"""
    out, d, i = [], 0, 0
    for m in re.finditer(r'"(?:[^"\\]|\\[\s\S])*"|\(\*|\*\)|\n', s):
        if d == 0: out.append(s[i:m.start()])
        i = m.end()
        if m[0] == "(*": d += 1
        elif m[0] == "*)": d = max(0, d - 1)
        elif d == 0 or m[0] == "\n": out.append(m[0])
    return "".join(out) + s[i:]

def read(folder):
    src = {}
    for f in sorted(glob.glob(folder + "/*.ML") + glob.glob(folder + "/Code/*.ML")): src[os.path.relpath(f, folder).replace("\\", "/")] = comments_out(open(f, encoding="utf-8").read())
    known = set(); strs = lambda s: STR.findall(s)
    def part(f, a, b):
        """the text from the pattern a to the next b"""
        s = src.get(f) or sys.exit("%s: no %s: is this the folder Semantic of Leanabelle?" % (folder, f)); m = re.search(a, s, re.M); e = m and re.compile(b, re.M).search(s, m.end())
        if not e: sys.exit("%s/%s: not found: %s. The checkers' sources have changed: tools/checker_names.py has to follow" % (folder, f, a))
        return s[m.end():e.start()]
    def some(x, what): return x or sys.exit("%s: nothing read of %s: tools/checker_names.py has to follow" % (folder, what))
    needs = collections.defaultdict(dict)
    def need(x, ys, why):
        known.update([x] + ys)
        for y in ys:
            if y != x: needs[x].setdefault(y, why)
    hand = some(re.findall(r'\(\s*"([^"]+)"\s*,\s*\(\s*\[([^\]]*)\]\s*,\s*((?:[^()"]|"(?:[^"\\]|\\[\s\S])*")*)\)\s*\)', part("sem_module.ML", r"^val hand =", r"^val unmodelled")), "hand")
    n = len(re.findall(r'\(\s*"[^"]+"\s*,', part("sem_module.ML", r"^val hand =", r"^val unmodelled")))
    if len(hand) != n: sys.exit("sem_module.ML: %d of the %d entries of hand read" % (len(hand), n))
    unfold = lambda s: s.removesuffix("_V_def")
    for x, ys, _ in hand: need(x, [unfold(y) for y in strs(ys)], "its proof by hand in sem_module.ML")
    for x, ys in some(re.findall(r'prim_deps "([^"]+)" = \[([^\]]*)\]', part("Code/sc_module.ML", r"^fun(?= prim_deps)", r"prim_deps _ =")), "prim_deps"): need(x, strs(ys), "its value in Code/sc_module.ML")
    for a in (r"^val rule_specs\b", r"^val zrule_specs\b"):
        t = part("Code/sc_module.ML", a, r"^  end$"); lets = {v: strs(l) for v, l in re.findall(r"val (\w+) = \[([^\]]*)\]", t)}
        rs = some(re.findall(r'\{rcs = "([^"]*)", ctor = "([^"]*)".*?consts = (\w+|\[[^\]]*\])', t, re.S), a)
        if len(rs) != t.count("{rcs = "): sys.exit("Code/sc_module.ML: %d of the %d entries of %s read" % (len(rs), t.count("{rcs = "), a))
        for r, c, cs in rs: need(r, ([c] if c else []) + (strs(cs) if cs[0] == "[" else some(lets.get(cs), cs)), "its equation in Code/sc_module.ML")
    ops = {}
    for x, eqs, subs, mems in some(re.findall(r'\("([^"]+)", \(@\{thm \w+\}, \[([^\]]*)\],\s*\[([^\]]*)\], \[([^\]]*)\]\)\)', part("sem_cert.ML", r"^val natops =", r"^fun nat_defs_c")), "natops"): ops[x] = strs(eqs), strs(subs), strs(mems)
    if len(ops) != part("sem_cert.ML", r"^val natops =", r"^fun nat_defs_c").count("@{thm"): sys.exit("sem_cert.ML: not all entries of natops read")
    def closure(x):
        eqs, subs, mems = ops[x]; return dict.fromkeys(["ImplAux.NatOp." + e for e in eqs] + mems + subs + [z for y in subs for z in closure(y)])
    nat = {x: list(closure(x)) for x in ops}; numerals = some(strs(part("Code/sc_module.ML", r"val has_nat = forall \(Symtab\.defined present\) \[", r"\]")), "has_nat"); known.update(numerals, nat, *nat.values()); known.update(e for x in ops.values() for e in x[0])
    c = src.get("sem_card.ML") or ""; last = re.search(r'^val last = "([^"]+)"', c, re.M); l = re.search(r"^val needs = \[(.*?)\]", c, re.M | re.S); grows = re.findall(r'add_growing \("([^"]+)"', c); proved = re.findall(r"store_thm \(\\<\^binding>\\<open>(\w+)", c)
    if not (last and l and grows and proved): sys.exit("sem_card.ML: last, needs, add_growing or store_thm not found: tools/checker_names.py has to follow")
    if set(re.findall(r"add_growing|store_thm|(?:Sem_Card|Sem_\w+)\.step\b", " ".join(v for k, v in src.items() if k not in ("sem_card.ML", "sem_facts.ML", "Code/sc_module.ML")))) - {"Sem_Card.step"}: sys.exit("the checkers prove something between modules in another place than sem_card.ML: tools/checker_names.py has to follow")
    want = strs(l[1]) + ([last[1]] if re.search(r"\blast\b", l[1]) else []); known.update(want, grows, [last[1]])
    if set(x for x in strs(re.sub(r'error \("[^"]*"', "", c)) if "." in x and not re.match(r"Sem_|SC_", x)) - set(want): sys.exit("sem_card.ML uses declarations that are not in needs")
    steps = [Step(last[1], want, grows, proved, [x for x, _, how in hand if any(p in how for p in proved)])]
    known.update(strs(part("Code/sc_module.ML", r"^val prim_names =", r"^fun prim_deps|^fun")))
    unknown = {}
    for f, s in src.items():
        for i, x in enumerate(s.split("\n"), 1):
            for y in STR.findall(x):
                y = unfold(y)
                if re.fullmatch(r"[A-Z]\w*(\.[\w']+)*", y) and not re.match(r"(Sem|SC)_", y) and y not in known: unknown.setdefault(y, "%s:%d" % (f, i))
    return Tables(needs, nat, numerals, steps, unknown)

if __name__ == "__main__":
    if len(sys.argv) != 2: sys.exit(__doc__)
    t = read(sys.argv[1])
    for x, ys in t.needs.items(): print("%s: after %s" % (x, ", ".join(ys)) if ys else x)
    for x, ys in t.nat.items(): print("numerals with %s: %s" % (x, ", ".join(ys)))
    print("numerals: " + ", ".join(t.numerals))
    for s in t.steps: print("after the module of %s, which are there by then: %s; then %s grows, and these can be used: %s" % (s.last, ", ".join(s.needs), ", ".join(s.grows), ", ".join(s.users)))
    print("texts in other places that look like names: " + ", ".join("%s (%s)" % x for x in t.unknown.items()))
