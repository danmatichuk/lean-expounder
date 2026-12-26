"""stage_cardinal.py NEED OUT LIST: proofs for the theorems 'the same value at every stage' of the operations on cardinals.

The stage runs of expounder (EXPOUND_STAGE_NEED) take these theorems as axioms: Cardinal.{u} at a larger stage is a
quotient of a larger type, so they do not hold by unfolding. One of them is about the model, Cardinal.mk._stage
(representatives of least rank; proved in Isabelle, Sem_Stage). The others follow from it and Mathlib's theorems on
Cardinal.lift, since the cumulative stages make the lift of a cardinal that cardinal itself:

    Cardinal.lift_self._stage' : (lift.{v,u} c : Cardinal.{max u v}) = c,

by mk_congr Equiv.ulift. NEED's axioms are replaced by theorems with these proofs, each put after the last theorem it
uses. The terms mix stages as no term of Lean does; expounder checks them.

Any other constant X with an equation X_def in the exports of LIST (Mathlib's irreducible definitions, opaque
constants): both sides by it, the right sides then being equal by unfolding.

stage_cardinal.py --uses: the names that these proofs speak of, "optional NAME" a line, for the roots of slice.py: a part of
the proof must have them too."""
import re, sys

if sys.argv[1:] == ['--uses']:
    src = open(__file__, encoding='utf-8').read()
    print('\n'.join('optional ' + n for n in sorted(set(re.findall(r"'((?:[A-Z]\w*|funext|propext)(?:\.[A-Za-z_]\w*)*)'", src))) if n != 'L'))
    sys.exit()

need, out, lst = sys.argv[1:4]

# ---- levels and terms: tuples; variables are objects, closed at the binders
class V:
    n = 0
    def __init__(s, ty): V.n += 1; s.k = V.n; s.ty = ty
P = lambda p: ('param', p); Z = ('zero',)
S = lambda l: ('succ', l)
def M(a, *r):
    for b in r: a = ('max', a, b)
    return a
IM = lambda a, b: ('imax', a, b)
C = lambda n, *ls: ('const', n, tuple(ls))
Sort = lambda l: ('sort', l); Type = lambda l: ('sort', S(l))
def App(f, *a):
    for x in a: f = ('app', f, x)
    return f
def Lam(ty, f): v = V(ty); return ('lam', v, f(v))
def Pi(ty, f): v = V(ty); return ('pi', v, f(v))

class Out:
    """lines of the need file: L and E numbers after those there"""
    def __init__(s, nl, ne): s.nl, s.ne = nl, ne; s.memo = {}; s.lines = []
    def put(s, k, b):
        if (k, b) not in s.memo:
            n = s.nl if k == 'L' else s.ne
            if k == 'L': s.nl += 1
            else: s.ne += 1
            s.memo[k, b] = n; s.lines.append('(%s %d %s)' % (k, n, b))
        return s.memo[k, b]
    def lv(s, l): return s.put('L', ' '.join([l[0]] + [str(s.lv(x)) if isinstance(x, tuple) else '"%s"' % x for x in l[1:]]))
    def tm(s, t, env=()):
        if isinstance(t, V): return s.put('E', 'bvar %d' % (len(env) - 1 - max(i for i, v in enumerate(env) if v is t)))
        if t[0] == 'sort': return s.put('E', 'sort %d' % s.lv(t[1]))
        if t[0] == 'const': return s.put('E', 'const "%s" (%s)' % (t[1], ' '.join(str(s.lv(l)) for l in t[2])))
        if t[0] in ('natlit', 'strlit'): return s.put('E', t[0] + ' ' + t[1])
        if t[0] == 'proj': return s.put('E', 'proj %s %d' % (t[1], s.tm(t[2], env)))
        if t[0] == 'app': return s.put('E', 'app %d %d' % (s.tm(t[1], env), s.tm(t[2], env)))
        return s.put('E', '%s %d %d' % (t[0], s.tm(t[1].ty, env), s.tm(t[2], env + (t[1],))))

# ---- equations
def Eq(l, T, a, b): return App(C('Eq', l), T, a, b)
def refl(l, T, a): return App(C('Eq.refl', l), T, a)
def symm(l, T, a, b, h): return App(C('Eq.symm', l), T, a, b, h)
def trans(l, T, a, b, c, h, k): return App(C('Eq.trans', l), T, a, b, c, h, k)
def congr(l, T, m, R, f, a, b, h): return App(C('congrArg', l, m), T, R, a, b, f, h)
def chain(l, T, a, *steps):
    """steps: (next term, proof)"""
    p = None; x = a
    for y, h in steps: p = h if p is None else trans(l, T, a, x, y, p, h); x = y
    return p
def up(l, T, l2, T2, a, b, h):
    """an equation in T as one in the larger type T2"""
    return App(C('Eq.rec', Z, l), T, a, Lam(T, lambda x: Lam(Eq(l, T, a, x), lambda _: Eq(l2, T2, a, x))), refl(l2, T2, a), b, h)

Card = lambda u: C('Cardinal', u)
cl = lambda u: S(S(u))          # the sort that Cardinal.{u} is in
lift = lambda v, u, c: App(C('Cardinal.lift', v, u), c)
mk = lambda u, a: App(C('Cardinal.mk', u), a)
SELF = "Cardinal.lift_self"
lself = lambda v, u, c: App(C(SELF, u, v), c)      # lift.{v,u} c = c in Cardinal.{max u v}

def lift_self():
    u, v = P('u'), P('v'); w = M(u, v)
    stmt = lambda c: Eq(cl(w), Card(w), lift(v, u, c), c)
    def at(a): ul = App(C('ULift', v, u), a); return App(C('Cardinal.mk_congr', w), ul, a, App(C('Equiv.ulift', v, u), a))
    return ('u', 'v'), Pi(Card(u), stmt), Lam(Card(u), lambda c: App(C('Cardinal.inductionOn', u), Lam(Card(u), stmt), c, Lam(Type(u), at)))

def stage(ps):   # u -> its larger stage
    return {p: M(P(p), P(p + '_s')) for p in ps}

def op2(name, thm):
    def f():
        u = P('u'); v = P('u_s'); w = M(u, v); T, l = Card(w), cl(w); o = lambda s, a, b: App(C(name, s), a, b)
        def pf(a, b):
            la, lb = lift(v, u, a), lift(v, u, b)
            return chain(l, T, o(u, a, b),
                (lift(v, u, o(u, a, b)), symm(l, T, lift(v, u, o(u, a, b)), o(u, a, b), lself(v, u, o(u, a, b)))),
                (o(w, la, lb), App(C(thm, u, v), a, b)),
                (o(w, a, lb), congr(l, T, l, T, Lam(T, lambda x: o(w, x, lb)), la, a, lself(v, u, a))),
                (o(w, a, b), congr(l, T, l, T, Lam(T, lambda x: o(w, a, x)), lb, b, lself(v, u, b))))
        return Lam(Card(u), lambda a: Lam(Card(u), lambda b: pf(a, b)))
    return f

def le_op():
    u = P('u'); v = P('u_s'); w = M(u, v); T, l = Card(w), cl(w); n = 'Cardinal.instLE.le_op'
    o = lambda s, a, b: App(C(n, s), a, b); Pr = Sort(Z); one = S(Z)
    def pf(a, b):
        la, lb = lift(v, u, a), lift(v, u, b); x, y = o(w, la, lb), o(u, a, b)
        return chain(one, Pr, y,
            (x, symm(one, Pr, x, y, App(C('propext'), x, y, App(C('Cardinal.lift_le', v, u), a, b)))),
            (o(w, a, lb), congr(l, T, one, Pr, Lam(T, lambda z: o(w, z, lb)), la, a, lself(v, u, a))),
            (o(w, a, b), congr(l, T, one, Pr, Lam(T, lambda z: o(w, a, z)), lb, b, lself(v, u, b))))
    return Lam(Card(u), lambda a: Lam(Card(u), lambda b: pf(a, b)))

def lift_stage():
    u, v = P('u'), P('v'); q = stage('uv'); u2, v2 = q['u'], q['v']; w, w2 = M(v, u), M(v2, u2); T, l = Card(w2), cl(w2)
    def pf(c):
        a, b = lift(u, v, c), lift(u2, v2, c)
        return trans(l, T, a, c, b, up(cl(w), Card(w), l, T, a, c, lself(u, v, c)), symm(l, T, b, c, lself(u2, v2, c)))
    return Lam(Card(v), pf)

def same_lift(name, thm):
    """a cardinal of every level, its own lift (thm)"""
    def f():
        u, v = P('u'), P('u_s'); w = M(v, u); a = C(name, u); la = lift(v, u, a)
        return trans(cl(w), Card(w), a, la, C(name, w), symm(cl(w), Card(w), la, a, lself(v, u, a)), C(thm, v, u))
    return f

def same_lift1(name, thm, dom):
    """same_lift for a function of an argument of the type dom, which has no levels"""
    def f():
        u, v = P('u_1'), P('u_1_s'); w = M(u, v); T, l = Card(w), cl(w)
        def pf(x):
            a = App(C(name, u), x); la = lift(v, u, a)
            return trans(l, T, a, la, App(C(name, w), x), symm(l, T, la, a, lself(v, u, a)), App(C(thm, v, u), x))
        return Lam(C(dom), pf)
    return f

def family(name, thm, up_, vp):
    """sum, prod: the values' stage by the theorem on lift, the index type's by unfolding. The levels that the
    solver chooses, of the result and of a function type, from the statements"""
    def f():
        u, v = P(up_), P(vp); us, vs = P(up_ + '_s'), P(vp + '_s'); u2, v2 = M(u, us), M(v, vs)
        def r(a, b):
            t = inst(name, (a, b), ())
            while t[0] == 'pi': t = t[2]
            return t[2][0]
        R = r(u, v); R2 = r(u2, v2); T, l = Card(R2), cl(R2)
        o = lambda a, b, I, f: App(C(name, a, b), I, f)
        def pf(I, f):
            x = o(u, v, I, f); W = M(R, vs); g = Lam(I, lambda i: lift(vs, v, App(f, i))); F = Pi(I, lambda _: Card(v2))
            y = o(u, v2, I, g); z = o(u, v2, I, f); Rm = M(R, vs); Tm, lm = Card(Rm), cl(Rm)
            fa = (I, Lam(I, lambda _: Card(v2)), g, f, Lam(I, lambda i: lself(vs, v, App(f, i)))); fl = (S(u), S(S(v2)))
            fe = App(C('funext', *fl), *fa)
            h = chain(lm, Tm, x, (lift(vs, R, x), symm(lm, Tm, lift(vs, R, x), x, lself(vs, R, x))),
                (y, App(C(thm, u, v, vs), I, f)), (z, congr(eqn(inst('funext', fl, fa))[0], F, lm, Tm, Lam(F, lambda k: o(u, v2, I, k)), g, f, fe)))
            return up(lm, Tm, l, T, x, z, h)
        return Lam(Type(u), lambda I: Lam(Pi(I, lambda _: Card(v)), lambda f: pf(I, f)))
    return f

def statement(name):
    """name's level parameters and type, from the exports: a function of the levels to a term"""
    keys = ['\n(%s "%s" ' % (k, name) for k in ('thm', 'def')]
    for p in open(lst, encoding='utf-8'):
        t = open(p.strip(), encoding='utf-8').read(); k = max(t.find(x) for x in keys)
        if k >= 0: break
    else: sys.exit('no theorem or definition ' + name)
    m = re.match(r'\((?:thm|def) "[^"]*" \(([^)]*)\) (\d+)', t[k + 1:]); ps = re.findall(r'"([^"]*)"', m[1])
    return ps, reader(ps, m[2], t[:k].split('\n'))

def reader(ps, n, lines):
    """the term with the number n of an export's lines: a function of the levels for the parameters ps"""
    L = {}; E = {}
    for l in lines:
        if l[:3] == '(L ': f = l[1:-1].split(' ', 3); L[f[1]] = f[2:]
        elif l[:3] == '(E ': f = l[1:-1].split(' ', 3); E[f[1]] = f[2:]
    def make(ls):
        sub = dict(zip(ps, ls))
        def lv(i):
            f = L[i]
            return Z if f[0] == 'zero' else sub[f[1].strip('"')] if f[0] == 'param' else (f[0],) + tuple(lv(x) for x in f[1].split())
        def tm(i, env):
            k, a = E[i]
            if k == 'bvar': return env[-1 - int(a)]
            if k == 'sort': return Sort(lv(a))
            if k == 'const': q = a.rindex(' ('); return C(a[:q].strip('"'), *[lv(x) for x in a[q + 2:-1].split()])
            if k in ('natlit', 'strlit'): return (k, a)
            if k == 'proj': q = a.rindex(' '); return ('proj', a[:q], tm(a[q + 1:], env))
            x, y = a.split()
            if k == 'app': return ('app', tm(x, env), tm(y, env))
            v = V(tm(x, env)); return (k, v, tm(y, env + (v,)))
        return tm(n, ())
    return make

def subst(t, at):
    """the variables of t by at: number of the variable to term"""
    if isinstance(t, V): return at.get(t.k, t)
    if t[0] in ('sort', 'const', 'natlit', 'strlit'): return t
    if t[0] == 'app': return ('app', subst(t[1], at), subst(t[2], at))
    if t[0] == 'proj': return ('proj', t[1], subst(t[2], at))
    w = V(subst(t[1].ty, at)); return (t[0], w, subst(t[2], {**at, t[1].k: w}))

def bydef(n):
    """by the equation n; lps: the levels of the theorem, st: its statement, which can have more arguments than n"""
    def f(lps, st):
        lv = st(list(map(P, lps))); own1 = st([P(p[:-2] if p.endswith('_s') and p[:-2] in lps else p) for p in lps])
        ps, make = statement(n); own = [p for p in lps if p + '_s' in lps]; t = make([P(p) for p in ps])
        while t[0] == 'pi': t = t[2]
        c = eqn(t)[2]
        while c[0] == 'app': c = c[1]
        at = {l[1]: p for l, p in zip(c[2], own)}; us = [P(at[p]) for p in ps]; q = stage(own); ws = [q[at[p]] for p in ps]
        a, b = make(us), make(ws); xs = []; ys = {}
        def go(a, b):
            if a[0] == 'pi': xs.append(a[1]); ys[b[1].k] = a[1]; return ('lam', a[1], go(a[2], b[2]))
            sb = lambda t: ys.get(t.k, t) if isinstance(t, V) else t if t[0] in ('sort', 'const', 'natlit', 'strlit') else ('proj', t[1], sb(t[2])) if t[0] == 'proj' else (t[0],) + tuple(ty(x) if i == 0 and t[0] != 'app' else sb(x) for i, x in enumerate(t[1:]))
            def ty(v): w = V(sb(v.ty)); ys[v.k] = w; return w
            b = sb(b); e, e1 = lv, own1; at = {}; at1 = {}
            for x in xs: at[e[1].k] = at1[e1[1].k] = x; e, e1 = e[2], e1[2]
            vs = []
            while e[0] == 'pi': v = V(subst(e[1].ty, at)); vs.append(v); at[e[1].k] = at1[e1[1].k] = v; e, e1 = e[2], e1[2]
            def side(a, m, ls):
                """the equation at the levels ls, for the arguments vs too; m: the level of its sides then"""
                l, T, c, r = eqn(a); h = App(C(n, *ls), *xs)
                if not vs: return l, T, c, r, h
                B = T
                for v in vs: B = subst(B[2], {B[1].k: v})
                return m, B, App(c, *vs), App(r, *vs), congr(l, T, m, B, Lam(T, lambda g: App(g, *vs)), c, r, h)
            l1, T1, c1, r1, h1 = side(a, eqn(e1)[0], us); l, T, c, r, h2 = side(b, eqn(e)[0], ws)
            t = trans(l, T, c1, r, c, h1 if l1 == l else up(l1, T1, l, T, c1, r1, h1), symm(l, T, c, r, h2))
            for v in reversed(vs): t = ('lam', v, t)
            return t
        return go(a, b)
    return f

def unfolds(n, x):
    """is n an equation with x at level parameters and variables on the left"""
    ps, make = statement(n); t = make([P(p) for p in ps])
    while t[0] == 'pi': t = t[2]
    try: return t[1][1][1][1] == 'Eq' and lhs(t[1][2]) == (x, True)
    except (IndexError, TypeError): return False

def lhs(c):
    while c[0] == 'app':
        if not isinstance(c[2], V): return False
        c = c[1]
    return c[0] == 'const' and (c[1], all(l[0] == 'param' for l in c[2]) and len(set(c[2])) == len(c[2]))

def eqn(t): return t[1][1][1][2][0], t[1][1][2], t[1][2], t[2]

def card(name):
    """the number of elements: the identity is a bijection between the type at the one stage and at the other"""
    def f(lps):
        u = next(p for p in lps if p + '_s' in lps); w = M(P(u), P(u + '_s')); u = P(u)
        return Lam(Type(u), lambda X: App(C(name + '_congr', u, w), X, X, App(C('Equiv.refl', S(u)), X)))
    return f

cache = {}
def inst(name, ls, args):
    """the statement of name at the levels ls, for the arguments args"""
    if name not in cache: cache[name] = statement(name)
    t = cache[name][1](ls); at = {}
    for x in args: at[t[1].k] = x; t = t[2]
    def sb(t):
        if isinstance(t, V): return at.get(t.k, t)
        if t[0] in ('sort', 'const'): return t
        if t[0] == 'app': return ('app', sb(t[1]), sb(t[2]))
        w = V(sb(t[1].ty)); at[t[1].k] = w; return (t[0], w, sb(t[2]))
    return sb(t)

def rank():
    """rank is an opaque constant: by its equation the supremum of the sizes of the independent sets, at either stage; both
    lifted are the same supremum at a stage above (lift_iSup; above w: the supremum there is over cardinals of level k + 1 at least), the sizes being bounded by that of the module"""
    r, m = P('u_1'), P('u_2'); ms = P('u_2_s'); w = M(m, ms); r2 = M(r, P('u_1_s'))
    rk = lambda a, b, xs: App(C('Module.rank', a, b), *xs)
    def sup(q, k, x):      # the right side of rank_def: iSup K I inst f
        y = eqn(inst('Module.rank_def', (q, k), x))[3]; return y, y[1][1][2], y[2]
    def lifted(k, y, I, f, X):
        """the lift of y above w as a supremum: the equation's level, type, sides, proof"""
        K = Card(k); a = S(k); le = C('Cardinal.instLE', k); top = mk(k, X)
        J = y[1][1][1][1][2][1]; sub = I[1][1][2][0]; rg = App(C('Set.range', a, J), K, I, f)   # J: the sort of I
        if J[0] != 'succ': sys.exit('Module.rank_def: the sort of the index type')
        ms = App(C('Set.instMembership', a), K); ml = inst('Set.instMembership', (a,), (K,))[1][1][2][1]
        Le = lambda c: App(C('LE.le', a), K, le, c, top); ub = App(C('upperBounds', a), K, le, rg)
        def bound(c):
            p = Lam(I, lambda i: Eq(S(a), K, ('app', f, i), c)); ex = App(C('Exists', J), I, p)
            sz = lambda i: App(C('Cardinal.mk_set_le', k), X, App(C('Subtype.val', sub), I[1][2], I[2], i))
            mt = lambda i: Lam(K, lambda z: Lam(Eq(S(a), K, ('app', f, i), z), lambda _: Le(z)))
            return Lam(ex, lambda h: App(C('Exists.rec', J), I, p, Lam(ex, lambda _: Le(c)),
                Lam(I, lambda i: Lam(Eq(S(a), K, ('app', f, i), c), lambda e: App(C('Eq.rec', Z, S(a)), K, ('app', f, i), mt(i), sz(i), c, e))), h))
        bd = App(C('Exists.intro', S(a)), K, Lam(K, lambda z: App(C('Membership.mem', a, ml), K, App(C('Set', a), K), ms, ub, z)), top, Lam(K, bound))
        lv = (S(w), J[1], k); return eqn(inst('Cardinal.lift_iSup', lv, (I, f, bd))) + (App(C('Cardinal.lift_iSup', *lv), I, f, bd),)
    def pf(*x):
        X = x[1]; ya, Ia, fa = sup(r, m, x); yb, Ib, fb = sup(r2, w, x); T, l = Card(w), cl(w); a, b = rk(r, m, x), rk(r2, w, x)
        l1, T1, c1, R1, h1 = lifted(m, ya, Ia, fa, X); l2, T2, c2, R2, h2 = lifted(w, yb, Ib, fb, X); z = T2[2][0]
        h = trans(l2, T2, c1, R2, c2, h1, symm(l2, T2, c2, R2, h2)); la, lb = lift(z, w, ya), lift(z, w, yb)
        k = App(C('Iff.mp'), Eq(cl(M(w, z)), Card(M(w, z)), la, lb), Eq(l, T, ya, yb), App(C('Cardinal.lift_inj', w, z), ya, yb), h)
        d = lambda q, k: App(C('Module.rank_def', q, k), *x)
        return chain(l, T, a, (ya, up(cl(m), Card(m), l, T, a, ya, d(r, m))), (yb, k), (b, symm(l, T, b, yb, d(r2, w))))
    return tele(r, m, pf)

def tele(r, m, f):
    return Lam(Type(r), lambda R: Lam(Type(m), lambda X: Lam(App(C('Semiring', r), R), lambda s: Lam(App(C('AddCommMonoid', m), X), lambda a:
        Lam(App(C('Module', r, m), R, X, s, a), lambda o: f(R, X, s, a, o))))))

def finrank():
    r, m = P('u_1'), P('u_2'); ms = P('u_2_s'); m2 = M(m, ms); r2 = M(r, P('u_1_s')); N = C('Nat'); one = S(Z)
    fr = lambda a, b, x: App(C('Module.finrank', a, b), *x); rk = lambda a, b, x: App(C('Module.rank', a, b), *x)
    def pf(*x):
        a = rk(r, m, x); la = lift(m2, m, a); b = rk(r2, m2, x)
        h = App(C('Cardinal.toNat_lift', m2, m), a)      # toNat (lift a) = toNat a
        T, l = Card(m2), cl(m2)
        coe = eqn(inst('Cardinal.toNat_lift', (m2, m), (a,)))[2][1]   # Cardinal.toNat as a function, at the levels that the solver chose
        tn = Lam(T, lambda c: App(coe, c))
        k = congr(l, T, one, N, tn, la, b, chain(l, T, la, (a, lself(m2, m, a)), (b, App(C('Module.rank._stage', r, m, P('u_1_s'), ms), *x))))
        return chain(one, N, fr(r, m, x), (App(tn, la), symm(one, N, App(tn, la), fr(r, m, x), h)), (fr(r2, m2, x), k))
    return tele(r, m, pf)

def about_mk():
    """what the proof of Cardinal.mk._stage in Isabelle (Sem_Stage, card_stage) takes from the checker: Cardinal and
    Cardinal.mk are the quotient and its map, the relation is the same at two levels, and it is an equivalence"""
    u = P('u'); w = M(u, P('u_s')); T = Type(u); two = S(S(u)); inst = C('Cardinal.isEquivalent', u); Pr = Sort(Z)
    r = lambda k: App(C('Setoid.r', S(S(k))), Type(k), C('Cardinal.isEquivalent', k))
    all2 = lambda b, f: b(T, lambda x: b(T, lambda y: f(x, y)))
    eqv = App(C('Setoid.iseqv', two), T, inst); R = App(r(u))
    rel = lambda x, y: App(r(u), x, y)
    return [('Cardinal._quot', ('u',), Eq(S(two), Sort(two), Card(u), App(C('Quot', two), T, r(u))), refl(S(two), Sort(two), Card(u))),
        ('Cardinal.mk._quot', ('u',), Pi(T, lambda x: Eq(two, Card(u), mk(u, x), App(C('Quot.mk', two), T, r(u), x))),
            Lam(T, lambda x: refl(two, Card(u), mk(u, x)))),
        ('Cardinal.isEquivalent._stage2', ('u', 'u_s'), all2(Pi, lambda x, y: Eq(S(Z), Pr, rel(x, y), App(r(w), x, y))),
            all2(Lam, lambda x, y: refl(S(Z), Pr, rel(x, y)))),
        ('Cardinal.isEquivalent._symm', ('u',), all2(Pi, lambda x, y: Pi(rel(x, y), lambda _: rel(y, x))),
            all2(Lam, lambda x, y: App(C('Equivalence.symm', two), T, r(u), eqv, x, y))),
        ('Cardinal.isEquivalent._trans', ('u',), all2(Pi, lambda x, y: Pi(T, lambda z: Pi(rel(x, y), lambda _: Pi(rel(y, z), lambda _: rel(x, z))))),
            all2(Lam, lambda x, y: Lam(T, lambda z: App(C('Equivalence.trans', two), T, r(u), eqv, x, y, z))))]

# the constant: its proof, the theorem it is put after
T = {'Cardinal.lift': (lift_stage, 'Cardinal.mk_congr'), 'Cardinal.aleph0': (same_lift('Cardinal.aleph0', 'Cardinal.lift_aleph0'), 'Cardinal.lift_aleph0'),
     'Cardinal.continuum': (same_lift('Cardinal.continuum', 'Cardinal.lift_continuum'), 'Cardinal.lift_continuum'),
     'Cardinal.ofENat': (same_lift1('Cardinal.ofENat', 'Cardinal.lift_ofENat', 'ENat'), 'Cardinal.lift_ofENat'),
     'Cardinal.instMul.mul_op': (op2('Cardinal.instMul.mul_op', 'Cardinal.lift_mul'), 'Cardinal.lift_mul'),
     'Cardinal.instAdd.add_op': (op2('Cardinal.instAdd.add_op', 'Cardinal.lift_add'), 'Cardinal.lift_add'),
     'Cardinal.instPowCardinal.pow_op': (op2('Cardinal.instPowCardinal.pow_op', 'Cardinal.lift_power'), 'Cardinal.lift_power'),
     'Cardinal.instLE.le_op': (le_op, 'Cardinal.lift_le'),
     'Cardinal.sum': (family('Cardinal.sum', 'Cardinal.lift_sum', 'u_1', 'u_2'), 'Cardinal.lift_sum'),
     'Cardinal.prod': (family('Cardinal.prod', 'Cardinal.lift_prod', 'u', 'u_1'), 'Cardinal.lift_prod'),
     'Module.rank': (rank, 'Module.rank_def'), 'Module.finrank': (finrank, 'Module.finrank'),
     'Nat.card': (card('Nat.card'), 'Nat.card_congr'), 'ENat.card': (card('ENat.card'), 'ENat.card_congr')}

L = [l.rstrip('\n') for l in open(need, encoding='utf-8')]
num = lambda k: max((int(m[1]) for m in (re.match(r'\(%s (\d+) ' % k, l) for l in L) if m), default=-1) + 1
axs = [m[1] for m in (re.match(r'\(axiom "(.*)\._stage"', l) for l in L) if m and m[1] not in T]
hasSelf = False   # an earlier run has put it in
for p in open(lst, encoding='utf-8'):
    t = open(p.strip(), encoding='utf-8').read()
    hasSelf = hasSelf or '\n(thm "%s" ' % SELF in t
    for x in axs:
        for n in (x + "_def'", x + '_def'):   # irreducible_def with a lemma name of its own: X_def'
            if '\n(thm "%s" ' % n in t and unfolds(n, x): T[x] = (bydef(n), n); break
O = Out(num('L'), num('E')); res = []; done = []; selfAfter = 'Cardinal.mk_congr'
G = []
for l in L:
    if l.startswith('(after '): G.append([l])
    else: G[-1].append(l)
def emit(after, name, lps, ty, val):
    """ty: a number of the file, or a term"""
    O.lines = []
    t = ty if isinstance(ty, int) else O.tm(ty); v = O.tm(val)
    return ['(after "%s")' % after] + O.lines + ['(thm "%s" (%s) %d %d)' % (name, ' '.join('"%s"' % p for p in lps), t, v)]
last = []; put = False; needSelf = any(re.match(r'\(axiom "(Cardinal\.lift|%s)\._stage"' % '|'.join(re.escape(k) for k in T), g[-1]) for g in G)
for g in G:
    m = re.match(r'\(axiom "(.*)\._stage" \(([^)]*)\) (\d+)\)$', g[-1])
    if not m or m[1] not in T: res += g; continue
    f, after = T[m[1]]
    keep = g[:-1]; lps = re.findall(r'"([^"]*)"', m[2])
    last.append((m[1], keep, emit(after, m[1] + '._stage', lps, int(m[3]), f(lps, *([reader(lps, m[3], L)] if f.__qualname__.startswith('bydef') else [])) if after in (m[1] + '_def', m[1] + "_def'", m[1] + '_congr') and m[1] != 'Module.rank' else f())))
if needSelf and not hasSelf:
    ps, ty, v = lift_self(); last.insert(0, (SELF, None, emit(selfAfter, SELF, ps, ty, v)))
order = [SELF] + list(T)
if any('(axiom "Cardinal.mk._stage"' in g[-1] for g in G):
    res = sum((emit('Cardinal.mk', *x) for x in about_mk()), []) + res
for n, keep, e in sorted(last, key=lambda x: order.index(x[0])):
    res.append(e[0]); res += (keep[1:] if keep else []) + e[1:]; done.append(n)
open(out, 'w', encoding='utf-8', newline='\n').write('\n'.join(res) + '\n')
print('proofs for', ', '.join(done))
