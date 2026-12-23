"""relist.py EXPORT OLDLIST NEWLIST IMPLDIR OLDDEPS NEWDEPS OLDNEEDED NEWNEEDED: the list with the modules of
EXPORT that differ from OpenAI's export (mod_erh) in place of the old ones, the dependency table, the needed names"""
import sys, os, filecmp, subprocess
exp, ol, nl, imp, od, nd, on, nn = sys.argv[1:]
sys.path.insert(0, 'CODE/leanabelle-overnight/k-parallel/Semantic')
import sem_certify as sc
O = 'CODE/leanabelle-alt/mod_erh/'; os.makedirs(imp, exist_ok=True)
paths = [l.rstrip('\n') for l in open(ol, encoding='utf-8')]; new = {}
for b in sorted(os.listdir(exp)):
    if not b.endswith('.sexp'): continue
    p = exp + '/' + b
    if os.path.exists(O + b) and filecmp.cmp(p, O + b, False): continue
    lines = [l.rstrip('\r\n') for l in open(p, encoding='utf-8', newline='')]
    r, changed, dropped = sc.impl_export(lines)
    if changed:
        q = imp + '/' + b[:-5] + '.impl.sexp'; open(q, 'w', encoding='utf-8', newline='\n').writelines(l + '\n' for l in r)
    else: q = p
    new[b[:-5]] = q; print(b, 'impl' if changed else '', dropped[:5])
out = []; used = {}
for p in paths:
    b = os.path.basename(p)[:-5]; m = b[:-5] if b.endswith('.impl') else b
    if m in new:
        if not p.startswith(('CODE/leanabelle-alt/mod_erh/', 'CODE/leanabelle-alt/ml/impl/')): print('KEPT', p); out.append(p); continue
        out.append(os.path.abspath(new[m]).replace('\\', '/')); used[b] = new[m]
        if os.path.basename(new[m])[:-5] != b: print('NAME CHANGED', b, new[m])
    else: out.append(p)
print('not in the list:', [m for m in new if m not in {b[:-5] if b.endswith('.impl') else b for b in used}])
open(nl, 'w', encoding='utf-8', newline='\n').write('\n'.join(out) + '\n')
subprocess.run([sys.executable, 'deps4.py', od, nd] + list(used.values()), check=True)
mods = {os.path.basename(p)[:-5] for p in used.values()}
need = [l.rstrip('\n') for l in open(on, encoding='utf-8')]; have = set(need)
add = [r[1] for r in (l.rstrip('\n').split('\t') for l in open(nd, encoding='utf-8')) if r[0] in mods and r[2] in ('def', 'thm', 'opaque', 'axiom') and r[1] not in have]
D = {}
for l in open(nd, encoding='utf-8'):
    r = l.rstrip('\n').split('\t'); D[r[1]] = r[3:]
S = set(need) | set(add); todo = list(S)   # what the new proofs use of the old modules, to the end
while todo:
    for x in D.get(todo.pop(), ()):
        if x in D and x not in S: S.add(x); add.append(x); todo.append(x)
open(nn, 'w', encoding='utf-8', newline='\n').write('\n'.join(need + add) + '\n'); print('needed +', len(add), add[:12])
