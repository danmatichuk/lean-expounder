"""stage_merge.py NEED LIST OUTDIR NEWLIST: the theorems of mlcheck's MLCHECK_STAGE_NEED run put into the modules of LIST.

Each after the declaration of its constant (a type and its constructors: after the type's recursor), none before
Eq.refl. A module that gets none is not copied: NEWLIST names the old file."""
import re, sys, os
need, lst, out, new = sys.argv[1:]
os.makedirs(out, exist_ok=True)
D = re.compile(r'^\((def|thm|opaque|axiom|ind|ctor|rec|quot) ("(?:[^"\\]|\\.)*"|\(u [^)]*\))')

def refs(l):
    """the L and E numbers a line refers to: (kind, own number, pieces) with pieces text or ('L'|'E', n)"""
    m = re.match(r'\(L (\d+) (\w+) ?(.*)\)$', l)
    if m:
        k, r = m[2], m[3]
        return 'L', int(m[1]), [k + ' '] + ([('L', int(x)) for x in r.split()] if k in ('succ', 'max', 'imax') else [r])
    m = re.match(r'\(E (\d+) (\w+) ?(.*)\)$', l, re.S)
    if m:
        k, r = m[2], m[3]
        if k == 'sort': p = [('L', int(r))]
        elif k == 'const': q = r.rindex('('); p = [r[:q] + '('] + [('L', int(x)) for x in r[q + 1:-1].split()] + [')']
        elif k in ('app', 'lam', 'pi'): p = [('E', int(x)) for x in r.split()]
        elif k == 'let': a, b, c, t = r.split(); p = [('E', int(a)), ('E', int(b)), ('E', int(c)), t]
        elif k == 'proj': q = r.rindex(' '); p = [r[:q], ('E', int(r[q + 1:]))]
        else: p = [r]
        return 'E', int(m[1]), [k + ' '] + p
    m = D.match(l)
    q = re.match(r'( \([^)]*\)) (\d+)(?: (\d+))?\)$', l[m.end():])
    return 'D', None, [l[:m.end()] + q[1]] + [('E', int(x)) for x in q.groups()[1:] if x]

groups = []; table = {}
for l in open(need, encoding='utf-8'):
    l = l.rstrip('\n')
    if l.startswith('(after '): groups.append([l[7:-1], None]); continue
    k, n, p = refs(l)
    if k == 'D': groups[-1][1] = p
    else: table[k, n] = p

def text(p, num):
    s = ''
    for x in p:
        t = x if isinstance(x, str) else str(num[x])
        s += (' ' if s and s[-1] not in ' (' and t != ')' else '') + t
    return s

want = {g[0] for g in groups}
paths = [l.strip() for l in open(lst, encoding='utf-8') if l.strip()]
bymod = {}; seen = {}; eq = None
for i, p in enumerate(paths):
    ls = open(p, encoding='utf-8').read().split('\n')
    decls = [(j, D.match(l)) for j, l in enumerate(ls) if l[:2] not in ('(E', '(L')]
    typ = lambda j, m: re.match(r' \([^)]*\) \d+ ("(?:[^"\\]|\\.)*")', ls[j][m.end():])[1]
    last = {}   # of a type: its last constructor, its recursor
    for j, m in decls:
        if m and m[1] == 'ctor': last[typ(j, m)] = j
        if m and m[1] == 'rec' and m[2].endswith('.rec"'): last[m[2][:-5] + '"'] = j
    for j, m in decls:
        if not m or m[2] not in want or m[2] in seen: continue
        a = j; ty = None
        if m[1] == 'ind': ty = m[2]
        elif m[1] == 'ctor': ty = typ(j, m)
        if ty: a = max(a, last.get(ty, j))
        seen[m[2]] = (i, j)
        bymod.setdefault(i, []).append((a, j, m[2]))
    if eq is None:
        q = [j for j, m in decls if m and m[2] == '"Eq.refl"']
        if q: eq = (i, max(q[0], last.get('"Eq"', 0)))
early = []
for i in list(bymod):
    for x in list(bymod[i]):
        if (i, x[0]) <= eq: bymod[i].remove(x); early.append((i, x))
early = [x[2] for i, x in sorted(early, key=lambda y: (y[1][2] != '"Eq"', y[0], y[1][1]))]
bymod.setdefault(eq[0], []).extend((eq[1], -len(early) + k, n) for k, n in enumerate(early))
G = dict(groups); n = 0
for i, xs in sorted(bymod.items()):
    if not xs: continue
    s = open(paths[i], encoding='utf-8').read(); ls = s.split('\n')
    ne = max(map(int, re.findall(r'^\(E (\d+)', s, re.M)), default=-1) + 1; nl = max(map(int, re.findall(r'^\(L (\d+)', s, re.M)), default=-1) + 1
    num = {}; put = {}
    for a, j, c in sorted(xs):
        o = put.setdefault(a, [])
        st = [x for x in G[c] if not isinstance(x, str)][::-1]
        while st:
            x = st[-1]
            if x in num: st.pop(); continue
            d = [y for y in table[x] if not isinstance(y, str) and y not in num]
            if d: st.extend(d[::-1]); continue
            st.pop()
            if x[0] == 'E': num[x] = ne; ne += 1
            else: num[x] = nl; nl += 1
            o.append('(%s %d %s)' % (x[0], num[x], text(table[x], num)))
        o.append(text(G[c], num) + ')'); n += 1
    r = []
    for j, l in enumerate(ls):
        r.append(l)
        if j in put: r.extend(put[j])
    p = os.path.join(out, os.path.basename(paths[i])); open(p, 'w', encoding='utf-8', newline='\n').write('\n'.join(r))
    paths[i] = os.path.abspath(p).replace('\\', '/')
open(new, 'w', encoding='utf-8', newline='\n').write('\n'.join(paths) + '\n')
print('%d theorems, %d put in; not found: %s' % (len(groups), n, sorted(want - set(seen))[:10]))
