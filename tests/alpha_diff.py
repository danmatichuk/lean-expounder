# Are the two sides of a traced defeq call ("[slow defeq ...] t  =?=  s") alpha-equivalent? Parses
# expounder's printed terms (Term.toString) and compares them with bound variables matched by scope;
# free variables must be the same. Prints the first place where they differ.
#   python -I alpha_diff.py FILE [line number of the trace line, 1-based within FILE]
import sys, re
sys.stdout.reconfigure(encoding='utf-8')
sys.setrecursionlimit(100000)
lines = open(sys.argv[1], encoding='utf-8', errors='replace').read().splitlines()
line = lines[int(sys.argv[2]) - 1] if len(sys.argv) > 2 else lines[0]
body = line.split('] ', 1)[1]
lhs, rhs = body.split('  =?=  ')
TOK = re.compile(r"\(|\)|=>|->|:=|;|:(?!=)|[^\s()]+")
def toks(s): return [t for t in TOK.findall(s) if t.strip()]
VAR = re.compile(r"^(x'?\d+)(.*)$")

def parse(ts):
    pos = [0]
    def peek(k=0): return ts[pos[0] + k] if pos[0] + k < len(ts) else None
    def eat(x=None):
        t = ts[pos[0]]
        if x is not None and t != x: raise SyntaxError(f'expected {x}, got {t} at {pos[0]}')
        pos[0] += 1; return t
    def term():
        if peek() == '(':
            if peek(1) == 'fun':
                eat('('); eat('fun'); v = eat(); eat(':'); ty = term(); eat('=>'); b = term(); eat(')')
                return ('lam', v, ty, b)
            if peek(1) == 'let':
                eat('('); eat('let'); v = eat(); eat(':='); x = term(); eat(';'); b = term(); eat(')')
                return ('let', v, x, b)
            if peek(1) == '(' and peek(3) == ':' and VAR.match(peek(2) or ''):
                eat('('); eat('('); v = eat(); eat(':'); ty = term(); eat(')'); eat('->'); b = term(); eat(')')
                return ('pi', v, ty, b)
            eat('('); parts = []
            while peek() != ')': parts.append(term())
            eat(')')
            r = parts[0]
            for p in parts[1:]: r = ('app', r, p)
            return r
        t = eat()
        m = VAR.match(t)
        if m: return ('var', m.group(1), m.group(2))   # a variable, maybe with a projection suffix
        return ('atom', t)
    r = term()
    return r

def show(t, d=3):
    if d == 0: return '…'
    k = t[0]
    if k == 'var': return t[1] + t[2]
    if k == 'atom': return t[1]
    if k == 'app': return '(' + show(t[1], d) + ' ' + show(t[2], d - 1) + ')'
    if k in ('lam', 'pi'): return f'({k} {t[1]} : {show(t[2], d-1)}, {show(t[3], d-1)})'
    return f'(let {t[1]} := {show(t[2], d-1)}; {show(t[3], d-1)})'

def alpha(a, b, ea, eb, path, depth):
    # ea, eb: bound variable -> binder depth
    if a[0] != b[0]: return path, f'kind {a[0]} vs {b[0]}', a, b
    k = a[0]
    if k == 'var':
        da, db = ea.get(a[1]), eb.get(b[1])
        if da is None and db is None:
            ok = a[1] == b[1]
            why = f'free variables {a[1]} vs {b[1]}'
        else:
            ok = da == db
            why = f'bound variables {a[1]} (binder {da}) vs {b[1]} (binder {db})'
        if not ok or a[2] != b[2]: return path, why if not ok else f'projection {a[2]} vs {b[2]}', a, b
        return None
    if k == 'atom':
        return None if a[1] == b[1] else (path, f'atoms {a[1]} vs {b[1]}', a, b)
    if k == 'app':
        return alpha(a[1], b[1], ea, eb, path + ['fn'], depth) or alpha(a[2], b[2], ea, eb, path + ['arg'], depth)
    # binders: the type (or value) outside, the body with the variable bound at this depth
    r = alpha(a[2], b[2], ea, eb, path + [k + '.type'], depth)
    if r: return r
    return alpha(a[3], b[3], {**ea, a[1]: depth}, {**eb, b[1]: depth}, path + [k + '.body'], depth + 1)

A, B = parse(toks(lhs)), parse(toks(rhs))
r = alpha(A, B, {}, {}, [], 0)
if r is None:
    print('alpha-equivalent')
else:
    path, why, a, b = r
    print('NOT alpha-equivalent:', why)
    print('at', '/'.join(path[-12:]), f'(depth {len(path)})')
    print('lhs here:', show(a, 4)); print('rhs here:', show(b, 4))
