"""stage_merge.py NEED LIST OUTDIR NEWLIST: the theorems of expounder's EXPOUND_STAGE_NEED run put into the modules of LIST.

Each after the declaration of its constant (a type and its constructors: after the type's recursor), none before
Eq.refl; several for one constant come in the order of NEED. A module that gets none is not copied: NEWLIST names the old
file."""
import re, sys, os; sys.setrecursionlimit(20000)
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
srcs = set()
for i, p in enumerate(paths):
    ls = open(p, encoding='utf-8').read().split('\n')
    decls = [(j, D.match(l)) for j, l in enumerate(ls) if l[:2] not in ('(E', '(L')]
    typ = lambda j, m: re.match(r' \([^)]*\) \d+ ("(?:[^"\\]|\\.)*"|\(u [^)]*\))', ls[j][m.end():])[1]
    last = {}   # of a type: its last constructor, its recursor
    for j, m in decls:
        if m and m[1] == 'ctor': last[typ(j, m)] = j
        if m and m[1] == 'rec' and m[2].endswith('.rec"'): last[m[2][:-5] + '"'] = j
    # a definition's theorem comes after those of the types that its value uses, which come after their recursors
    at = {m[2]: (j, m[1]) for j, m in decls if m}; E = {}
    for l in ls:
        if l[:2] == '(E':
            _, k, q = l.split(' ', 2)
            E[k] = l
    home = {}   # the constant whose theorem is put after another declaration: after that one
    for a, g in groups:
        n0 = re.match(r'\(thm "(.*)\._stage"', g[0]) if isinstance(g[0], str) else None
        if n0 and '"%s"' % n0[1] != a and a in at: home['"%s"' % n0[1]] = at[a][0]; srcs.add(a)
    memo = {}
    def after(j):
        if j in memo: return memo[j]
        memo[j] = r = j; st = re.findall(r' (\d+)', re.sub(r'"(?:[^"\\]|\\.)*"', '', ls[j][D.match(ls[j]).end():].split(')', 1)[1]))[:2]; seenE = set()
        while st:
            k = st.pop()
            if k in seenE or k not in E: continue
            seenE.add(k); q = E[k].split(' ', 3)
            if q[2] == 'const':
                c = re.match(r'"(?:[^"\\]|\\.)*"|\(u [^)]*\)', q[3])[0]
                if c in at:
                    i2, kd = at[c]
                    if c in home and i2 < j: r = max(r, home[c])
                    r = max(r, last.get(c, i2) if kd == 'ind' and c in want else after(i2) if kd == 'def' and i2 < j else i2 if i2 < j else j)
            elif q[2] in ('app', 'lam', 'pi', 'let', 'proj'): st.extend(re.findall(r'\d+', re.sub(r'"(?:[^"\\]|\\.)*"', '', q[3])))
        memo[j] = r; return r
    for j, m in decls:
        if not m or m[2] not in want or m[2] in seen: continue
        a = after(j) if m[1] == 'def' else j; ty = None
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
G = {}; n = 0
for a, p in groups: G.setdefault(a, []).append(p)
for i, xs in sorted(bymod.items()):
    if not xs: continue
    s = open(paths[i], encoding='utf-8').read(); ls = s.split('\n')
    ne = max(map(int, re.findall(r'^\(E (\d+)', s, re.M)), default=-1) + 1; nl = max(map(int, re.findall(r'^\(L (\d+)', s, re.M)), default=-1) + 1
    num = {}; put = {}
    for a, j, c in sorted(xs, key=lambda x: (x[0], x[2] not in srcs, x[1])):   # first the ones the others there use
        o = put.setdefault(a, [])
        for g in G[c]:
            st = [x for x in g if not isinstance(x, str)][::-1]
            while st:
                x = st[-1]
                if x in num: st.pop(); continue
                d = [y for y in table[x] if not isinstance(y, str) and y not in num]
                if d: st.extend(d[::-1]); continue
                st.pop()
                if x[0] == 'E': num[x] = ne; ne += 1
                else: num[x] = nl; nl += 1
                o.append('(%s %d %s)' % (x[0], num[x], text(table[x], num)))
            o.append(text(g, num) + ')'); n += 1
    # theorems by an equation X_def of an earlier run: they asked for the new ones, so they come after them
    byeq = lambda c: re.search(r"_def'?\"$", c)
    late = max((a for a, j, c in xs if byeq(c)), default=-1)
    names = {m[2] for m in map(D.match, ls) if m}
    for j, l in enumerate(ls[:late + 1]):
        m = re.match(r'\(thm "(.*)\._stage" ', l)
        if m and ('"%s_def"' % m[1] in names or '"%s_def\'"' % m[1] in names): put[late].append(l); ls[j] = None
    r = []
    for j, l in enumerate(ls):
        if l is not None: r.append(l)
        if j in put: r.extend(put[j])
    p = os.path.join(out, os.path.basename(paths[i])); open(p, 'w', encoding='utf-8', newline='\n').write('\n'.join(r))
    paths[i] = os.path.abspath(p).replace('\\', '/')
open(new, 'w', encoding='utf-8', newline='\n').write('\n'.join(paths) + '\n')
print('%d theorems, %d put in; not found: %s' % (len(groups), n, sorted(want - set(seen))[:10]))
