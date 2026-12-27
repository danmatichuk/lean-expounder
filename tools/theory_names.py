"""The declarations of Lean that Isabelle's final theories name: what a set of derivations must have for them.

    theory_names.py --modules proof.modules FILE.thy FILE.ML ... > final.names

proof.modules: the names in Lean's export, by module (the exporter writes it). The files: the final theories and the bridge that they use
(Bridge_Sem/*.thy of the proof's Isabelle repository, Semantic/Bridge/*.thy and *.ML of Leanabelle). From each file:

- a text in quotes or in \\<open>..\\<close> that is the name of a declaration of the export: Sem_Port takes the names so, and the
  explanations have the theorems' names so;
- with a function that puts a prefix before a name, "PREFIX" ^ "." ^ c, also what is a name with the prefix.

- an entry of a list of texts, ["a", "b"], or what is given to Sem_Port with its kind, also if it is the name of such a declaration and more, Nat.zero: the list of
  modules has a type without its constructors.

An error, with exit code 1: such an entry that the export has in none of these forms, if it has a dot or the file puts prefixes before names. Then the theories need something that this
export lacks, or this program does not understand them."""
import argparse, os, re, sys
STR = r'"((?:[^"\\\n]|\\.)*)"'
def names(text, have):
    """the names in a theory's or ML file's text, and what should be one and is not"""
    text = re.sub(r"\(\*.*?\*\)", lambda m: " ".join(re.findall(r"\\<open>[^\\\s]+\\<close>", m[0])), text, flags=re.S)
    pre = sorted(set(re.findall(r'"([\w.\']+)"\s*\^\s*"\."\s*\^', text))) + sorted({p[:-1] for p in re.findall(r'"([\w.\']+\.)"\s*\^', text)})
    def at(s): return {x for x in [s] + [p + "." + s for p in pre] if x in have}
    found, odd = set(), []
    for s in re.findall(STR, text) + re.findall(r"\\<open>([^\\\s]+)\\<close>", text): found |= at(s)
    must = [s for l in re.findall(r"\[\s*((?:%s\s*,?\s*)+)\]" % STR.replace("(", "(?:", 1), text) for s in re.findall(STR, l[0] if isinstance(l, tuple) else l)]
    must += re.findall(r"Sem_Port\.\w+\s*,\s*" + STR, text)
    part = lambda s: "." in s and s.rsplit(".", 1)[0] in have; found |= {s for s in must if part(s)}
    return found, [s for s in dict.fromkeys(must) if not at(s) and not part(s) and (pre or "." in s)]
if __name__ == "__main__":
    A = argparse.ArgumentParser(); A.add_argument("--modules", required=True); A.add_argument("files", nargs="+"); a = A.parse_args()
    sys.stdout.reconfigure(encoding="utf-8", newline="\n"); sys.stderr.reconfigure(encoding="utf-8")
    have = {l.rstrip("\r\n")[1:] for l in open(a.modules, encoding="utf-8") if l.startswith(" ")}; all_, bad = set(), 0
    for f in a.files:
        n, odd = names(open(f, encoding="utf-8").read(), have); all_ |= n
        for s in odd: print("%s: %s is no declaration of the export" % (os.path.basename(f), s), file=sys.stderr); bad += 1
    if not all_: print("the files name nothing that the export has", file=sys.stderr)
    print("\n".join(sorted(all_))); sys.exit(1 if bad or not all_ else 0)
