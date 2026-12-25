#!/usr/bin/env python3
# ckw.py CONF DEPS [SOLVED.list]: check that every exact name in the conf's widen lists
# names a real declaration, and (with SOLVED) that its module is one being solved.
# Exits 1 and lists the offenders, so a round stops before a widen setting silently does nothing.
import os, re, subprocess, sys

conf, deps = sys.argv[1], sys.argv[2]
solved = sys.argv[3] if len(sys.argv) > 3 else None

# exact-name lists (prefix lists like POLYTHM/POLYDEF/WIDETYPE are matched by prefix, not checked here)
EXACT = ["MLCHECK_RL_POLYFIELD", "MLCHECK_RL_INDSTRICT", "MLCHECK_RL_WIDEIDX", "MLCHECK_RL_WIDESKIP"]

# read the conf's values from its text (single-line assignments; handles VAR=${NAME-default})
env = {}
text = open(conf, encoding="utf-8").read()
for var in EXACT:
    m = re.search(r"\b%s=(.*)" % re.escape(var), text)
    if not m:
        continue
    v = m.group(1).strip()
    d = re.match(r"\$\{[A-Za-z_][A-Za-z0-9_]*-(.*)\}$", v)  # ${NAME-default} -> default
    if d:
        v = d.group(1)
    env[var] = v

def names(val):
    for raw in val.split(","):
        raw = raw.strip()
        if not raw:
            continue
        raw = raw.lstrip("-")           # a leading - is an exclusion, still a name to exist
        raw = raw.split(":", 1)[0]      # drop :idx (WIDEIDX/WIDESKIP)
        raw = raw.split("^", 1)[0]      # drop ^k
        raw = raw.rstrip("=")           # drop the = of an exact exclusion
        if not raw or raw.endswith(".") or raw.endswith("*"):
            continue                    # a prefix / wildcard, not an exact name
        yield raw

# declaration name -> module, from deps col2 -> col1
decl_mod = {}
with open(deps, encoding="utf-8") as f:
    for line in f:
        c = line.rstrip("\n").split("\t")
        if len(c) >= 2:
            decl_mod.setdefault(c[1], c[0])

solved_mods = None
if solved:
    solved_mods = set()
    with open(solved, encoding="utf-8") as f:
        for line in f:
            m = re.search(r"/([^/]+?)\.sexp", line)
            if m:
                solved_mods.add(m.group(1))

missing, unsolved = [], []
for var in EXACT:
    for nm in names(env.get(var, "")):
        if nm not in decl_mod:
            missing.append("%s: %s" % (var, nm))
        elif solved_mods is not None and decl_mod[nm] not in solved_mods:
            unsolved.append("%s: %s (in %s, not solved)" % (var, nm, decl_mod[nm]))

total = sum(1 for v in EXACT for _ in names(env.get(v, "")))
strict = os.environ.get("CKW_STRICT") == "1"
for m in missing:
    print("ERROR widen name does not exist -- " + m)
for u in unsolved:
    print(("ERROR" if strict else "warn") + " widen name not in a solved module -- " + u)
if missing or (unsolved and strict):
    sys.exit(1)
print("ckw: %d exact widen names exist%s" %
      (total, "; %d not solved this round (see warnings)" % len(unsolved) if unsolved else ", all solved" if solved else ""))
