# One declaration of an export file as a module file of its own, under a new name, for checking it
# alone on top of a saved state that already has everything it uses (and the original):
#   python -I extract_decl.py SRC.sexp NAME NEWNAME OUT.sexp
# The E/L nodes it needs are written renumbered, then the declaration and its size line.
import sys, re
TOK = re.compile(r'"(?:[^"\\]|\\.)*"|[()]|[^\s()]+')
def parse_list(toks, i):
    out = []; i += 1
    while toks[i] != ')':
        if toks[i] == '(':
            sub, i = parse_list(toks, i); out.append(sub)
        else:
            out.append(toks[i]); i += 1
    return out, i + 1
def fmt(x): return '(' + ' '.join(fmt(y) for y in x) + ')' if isinstance(x, list) else x
def nm(x):
    # a name as the export writes it: "..." or (u bytes...) for non-ASCII
    return x.strip('"') if isinstance(x, str) else bytes(int(b) for b in x[1:]).decode('utf-8')
def enc(s):
    return '"' + s + '"' if all(32 <= ord(c) < 127 and c not in '"\\' for c in s) else '(u ' + ' '.join(str(b) for b in s.encode('utf-8')) + ')'

src, name, newname, out = sys.argv[1:5]
E, L, decl, size = {}, {}, None, None
for line in open(src, encoding='utf-8'):
    if not line.startswith('(') or len(line) < 4: continue
    it, _ = parse_list(TOK.findall(line), 0)
    if it[0] == 'E': E[it[1]] = it
    elif it[0] == 'L': L[it[1]] = it
    elif it[0] in ('def', 'thm', 'opaque') and nm(it[1]) == name: decl = it
    elif it[0] == 'size' and nm(it[1]) == name: size = it
assert decl, f'{name} not found'
def kids(it):
    k = it[2]; a = it[3:]
    return a if k in ('app', 'pi', 'lam') else a[:3] if k == 'let' else [a[2]] if k == 'proj' else []
newE, newL, lines = {}, {}, ['(']
def lv(i):
    if i in newL: return newL[i]
    it = L[i]; k = it[2]
    args = [lv(x) for x in it[3:]] if k in ('succ', 'max', 'imax') else it[3:]
    j = str(len(newL)); newL[i] = j
    lines.append('(L ' + j + ' ' + k + ''.join(' ' + fmt(a) for a in args) + ')'); return j
def ex(i):
    stack = [(i, False)]
    while stack:
        n, done = stack.pop()
        if n in newE: continue
        it = E[n]; k = it[2]; a = it[3:]
        if not done:
            stack.append((n, True)); stack += [(c, False) for c in kids(it) if c not in newE]; continue
        if k in ('app', 'pi', 'lam'): args = [newE[x] for x in a]
        elif k == 'let': args = [newE[x] for x in a[:3]] + a[3:]
        elif k == 'proj': args = [a[0], a[1], newE[a[2]]]
        elif k == 'const': args = [a[0], [lv(x) for x in a[1]]]
        elif k == 'sort': args = [lv(a[0])]
        else: args = a
        j = str(len(newE)); newE[n] = j
        lines.append('(E ' + j + ' ' + k + ''.join(' ' + fmt(x) for x in args) + ')')
    return newE[i]
d = list(decl); d[1] = enc(newname); d[3] = ex(decl[3])
if decl[0] in ('def', 'thm', 'opaque'): d[4] = ex(decl[4])
lines.append(fmt(d))
if size: lines.append(fmt(['size', enc(newname)] + size[2:]))
lines.append(')')
with open(out, 'w', encoding='utf-8', newline='\n') as f: f.write('\n'.join(lines) + '\n')
print(out, len(lines), 'lines')
