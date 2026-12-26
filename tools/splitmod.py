"""splitmod.py LIST MODULE NEW NAME: MODULE.sexp cut in two after the declaration NAME: NEW.sexp, then MODULE.sexp; LIST with both"""
import os, re, sys
lst, mod, new, last = sys.argv[1:5]; L = [l.strip() for l in open(lst, encoding="utf-8") if l.strip()]
i, = [k for k, p in enumerate(L) if os.path.basename(p) == mod + ".sexp"]; p = L[i]; q = os.path.dirname(p) + "/" + new + ".sexp"
a = []; b = []; after = False; hit = False
for l in open(p, encoding="utf-8"):
    if l[:3] in ("(E ", "(L ") or not l.startswith("(") or l.strip() == "(": a.append(l); b.append(l); continue
    m = re.match(r'^\(\w+ "((?:[^"\\]|\\.)*)"', l)
    if hit and m[1] != last: after = True
    (b if after else a).append(l); hit = hit or m[1] == last
if not after: sys.exit("no " + last)
open(q, "w", encoding="utf-8", newline="\n").writelines(a); open(p, "w", encoding="utf-8", newline="\n").writelines(b)
L.insert(i, q); open(lst, "w", encoding="utf-8", newline="\n").writelines(x + "\n" for x in L)