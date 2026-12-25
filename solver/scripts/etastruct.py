"""etastruct.py LIST OUTDIR NEWLIST THEOREM..: a theorem X : forall xs, S ps for a structure S in Prop with one field, taken
apart and put together again: X._up is the old one, X := fun xs => S.mk ps (fun ys => S.out ps (X._up xs) ys).
A field about all types of a level then gives the one about those of a lower level."""
import sys, re, os
lst, out, new, *names = sys.argv[1:]
os.makedirs(out, exist_ok=True)
paths = [l.rstrip('\n') for l in open(lst, encoding='utf-8')]
class F:
    def __init__(s, p):
        s.p = p; s.ls = open(p, encoding='utf-8').read().split('\n'); s.L = {}; s.E = {}; s.memo = {}
        for l in s.ls:
            if l[:2] == '(L': _, k, r = l[:-1].split(' ', 2); s.L[int(k)] = r
            elif l[:2] == '(E': _, k, r = l[:-1].split(' ', 2); s.E[int(k)] = r
        s.ne = max(s.E) + 1; s.nl = max(s.L) + 1; s.put = {}; s.add = []
        s.rev = {('E', r): k for k, r in s.E.items()}; s.rev.update({('L', r): k for k, r in s.L.items()})
    def lv(s, k):
        q = s.L[k].split(' '); return (q[0],) + tuple(x if x[0] == '"' else s.lv(int(x)) for x in q[1:])
    def tm(s, k):
        if k in s.memo: return s.memo[k]
        r = s.E[k]; q = r.split(' ', 1)
        if q[0] == 'const':
            m = re.match(r'("(?:[^"\\]|\\.)*") \(([^)]*)\)', q[1]); t = ('const', m[1], tuple(s.lv(int(x)) for x in m[2].split()))
        elif q[0] == 'sort': t = ('sort', s.lv(int(q[1])))
        elif q[0] == 'bvar': t = ('bvar', int(q[1]))
        elif q[0] in ('app', 'lam', 'pi'): a, b = q[1].split(' ')[:2]; t = (q[0], s.tm(int(a)), s.tm(int(b)))
        elif q[0] == 'proj': a, i, e = q[1].rsplit(' ', 2); t = ('proj', a, i, s.tm(int(e)))
        elif q[0] == 'let': t = ('let',) + tuple(s.tm(int(x)) for x in q[1].split(' ')[:3])
        else: t = ('raw', r)
        s.memo[k] = t; return t
    def new(s, kind, r):
        if (kind, r) in s.rev: return s.rev[kind, r]
        k = s.ne if kind == 'E' else s.nl
        if kind == 'E': s.ne += 1
        else: s.nl += 1
        s.rev[kind, r] = k; s.add.append('(%s %d %s)' % (kind, k, r)); return k
    def wl(s, l): return s.new('L', ' '.join([l[0]] + [str(s.wl(x)) if isinstance(x, tuple) else x for x in l[1:]]))
    def w(s, t):
        k = t[0]
        if k == 'const': r = 'const %s (%s)' % (t[1], ' '.join(str(s.wl(l)) for l in t[2]))
        elif k == 'sort': r = 'sort %d' % s.wl(t[1])
        elif k == 'bvar': r = 'bvar %d' % t[1]
        elif k == 'raw': r = t[1]
        elif k == 'proj': r = 'proj %s %s %d' % (t[1], t[2], s.w(t[3]))
        else: r = ' '.join([k] + [str(s.w(x)) for x in t[1:]])
        return s.new('E', r)
def smap(t, f, d=0):
    """bvars at depth d"""
    k = t[0]
    if k == 'bvar': return f(t[1], d)
    if k == 'app': return ('app', smap(t[1], f, d), smap(t[2], f, d))
    if k in ('lam', 'pi'): return (k, smap(t[1], f, d), smap(t[2], f, d + 1))
    if k == 'let': return (k, smap(t[1], f, d), smap(t[2], f, d), smap(t[3], f, d + 1))
    if k == 'proj': return t[:3] + (smap(t[3], f, d),)
    return t
def up(t, n): return smap(t, lambda i, d: ('bvar', i + n if i >= d else i))
def inst(t, a): return smap(t, lambda i, d: ('bvar', i) if i < d else up(a, d) if i == d else ('bvar', i - 1))
def lsub(l, s): return s.get(l[1], l) if l[0] == 'param' else (l[0],) + tuple(lsub(x, s) if isinstance(x, tuple) else x for x in l[1:])
def tsub(t, s):
    k = t[0]
    if k == 'const': return (k, t[1], tuple(lsub(l, s) for l in t[2]))
    if k == 'sort': return (k, lsub(t[1], s))
    if k in ('bvar', 'raw'): return t
    if k == 'proj': return t[:3] + (tsub(t[3], s),)
    return (k,) + tuple(tsub(x, s) for x in t[1:])
def apps(f, xs):
    for x in xs: f = ('app', f, x)
    return f
D = re.compile(r'^\((def|thm|ctor|opaque|axiom) ("(?:[^"\\]|\\.)*") \(([^)]*)\) (\d+)(?: (\d+))?')
def find(n):
    for i, p in enumerate(paths):
        s = open(p, encoding='utf-8').read()
        if re.search(r'^\((def|thm|ctor|opaque|axiom) ' + re.escape(n) + ' ', s, re.M): return i
files = {}
def get(i): return files.setdefault(i, F(paths[i]))
def decl(f, n):
    for j, l in enumerate(f.ls):
        m = D.match(l)
        if m and m[2] == n: return j, m
for x in names:
    n = '"%s"' % x; i = find(n); f = get(i); j, m = decl(f, n); lps = m[3].split()
    ty = f.tm(int(m[4])); xs = []; t = ty
    while t[0] == 'pi': xs.append(t[1]); t = t[2]
    ps = []; h = t
    while h[0] == 'app': ps.insert(0, h[2]); h = h[1]
    S = h[1].strip('"'); mk, o = '"%s.mk"' % S, '"%s.out"' % S; g = get(find(mk)); _, mm = decl(g, mk)
    q = tsub(g.tm(int(mm[4])), dict(zip(mm[3].split(), h[2])))
    for a in ps: assert q[0] == 'pi'; q = inst(q[2], a)
    assert q[0] == 'pi'; fld = q[1]; ys = []; b = fld
    while b[0] == 'pi': ys.append(b[1]); b = b[2]
    k, N = len(ys), len(xs)
    old = apps(('const', '"%s._up"' % x, tuple(('param', l) for l in lps)), [('bvar', N - 1 - r + k) for r in range(N)])
    v = apps(('const', o, h[2]), [up(a, k) for a in ps] + [old] + [('bvar', k - 1 - r) for r in range(k)])
    for y in reversed(ys): v = ('lam', y, v)
    v = apps(('const', mk, h[2]), ps + [v])
    for y in reversed(xs): v = ('lam', y, v)
    f.add = []; e = f.w(v)
    f.ls[j:j + 1] = [f.ls[j].replace(n, '"%s._up"' % x, 1)] + f.add + ['(thm %s (%s) %s %d)' % (n, m[3], m[4], e)]
    print(x, 'structure', S, 'arguments', N, 'field', k)
    f.dirty = True
for i, f in files.items():
    if hasattr(f, 'dirty'):
        p = os.path.join(out, os.path.basename(paths[i])); open(p, 'w', encoding='utf-8', newline='\n').write('\n'.join(f.ls)); paths[i] = os.path.abspath(p).replace('\\', '/')
open(new, 'w', encoding='utf-8', newline='\n').write('\n'.join(paths) + '\n')
