"""stage_cardinal.py NEED OUT: proofs for the theorems 'the same value at every stage' of the operations on cardinals.

The stage runs of mlcheck (MLCHECK_STAGE_NEED) take these theorems as axioms: Cardinal.{u} at a larger stage is a
quotient of a larger type, so they do not hold by unfolding. One of them is about the model, Cardinal.mk._stage
(representatives of least rank; proved in Isabelle, Sem_Stage). The others follow from it and Mathlib's theorems on
Cardinal.lift, since the cumulative stages make the lift of a cardinal that cardinal itself:

    Cardinal.lift_self._stage' : (lift.{v,u} c : Cardinal.{max u v}) = c,

by mk_congr Equiv.ulift. NEED's axioms are replaced by theorems with these proofs, each put after the last theorem it
uses. The terms mix stages as no term of Lean does; mlcheck checks them."""
import re, sys

need, out = sys.argv[1:3]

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

def aleph0():
    u, v = P('u'), P('u_s'); w = M(v, u); a = C('Cardinal.aleph0', u); la = lift(v, u, a)
    return trans(cl(w), Card(w), a, la, C('Cardinal.aleph0', w), symm(cl(w), Card(w), la, a, lself(v, u, a)), C('Cardinal.lift_aleph0', v, u))

def family(name, thm, up_, vp):
    """sum, prod: the values' stage by the theorem on lift, the index type's by unfolding"""
    def f():
        u, v = P(up_), P(vp); us, vs = P(up_ + '_s'), P(vp + '_s'); u2, v2 = M(u, us), M(v, vs)
        r = lambda a, b: M(S(a), M(b, a)); R = r(u, v); R2 = r(u2, v2); T, l = Card(R2), cl(R2)
        o = lambda a, b, I, f: App(C(name, a, b), I, f)
        def pf(I, f):
            x = o(u, v, I, f); W = M(R, vs); g = Lam(I, lambda i: lift(vs, v, App(f, i))); F = Pi(I, lambda _: Card(v2))
            y = o(u, v2, I, g); z = o(u, v2, I, f); Rm = M(R, vs); Tm, lm = Card(Rm), cl(Rm)
            fe = App(C('funext', S(u), S(S(v2))), I, Lam(I, lambda _: Card(v2)), g, f, Lam(I, lambda i: lself(vs, v, App(f, i))))
            h = chain(lm, Tm, x, (lift(vs, R, x), symm(lm, Tm, lift(vs, R, x), x, lself(vs, R, x))),
                (y, App(C(thm, u, v, vs), I, f)), (z, congr(IM(S(u), S(S(v2))), F, lm, Tm, Lam(F, lambda k: o(u, v2, I, k)), g, f, fe)))
            return up(lm, Tm, l, T, x, z, h)
        return Lam(Type(u), lambda I: Lam(Pi(I, lambda _: Card(v)), lambda f: pf(I, f)))
    return f

def rankSup(r, m, R, X, sr, am, mo):
    """the right side of Module.rank_def"""
    K = Card(m); a = S(m); st = App(C('Set', m), X)
    li = Lam(st, lambda s: App(C('LinearIndepOn', m, r, m), X, R, X, App(C('id', a), X), sr, am, mo, s)); sub = App(C('Subtype', a), st, li)
    i = C('Cardinal.instConditionallyCompleteLinearOrderBot', m)
    for n in ('ConditionallyCompleteLinearOrderBot.toConditionallyCompleteLinearOrder', 'ConditionallyCompleteLinearOrder.toConditionallyCompleteLattice',
              'ConditionallyCompleteLattice.toConditionallyCompletePartialOrder', 'ConditionallyCompletePartialOrder.toConditionallyCompletePartialOrderSup',
              'ConditionallyCompletePartialOrderSup.toSupSet'): i = App(C(n, a), K, i)
    return App(C('iSup', a, a), K, sub, i, Lam(sub, lambda s: mk(m, App(C('Set.Elem', m), X, App(C('Subtype.val', a), st, li, s)))))

def rank():
    r, m = P('u_1'), P('u_2'); ms = P('u_2_s'); m2 = M(m, ms); r2 = M(r, P('u_1_s')); T, l = Card(m2), cl(m2)
    n = 'Module.rank'; rk = lambda a, b, xs: App(C(n, a, b), *xs)
    def pf(*x):
        R, X, sr, am, mo = x; a, b = rk(r, m, x), rk(r, m2, x)
        e = App(C('LinearEquiv.refl', r, m), R, X, sr, am, mo)
        h = App(C('LinearEquiv.lift_rank_eq', r, m, m2), R, X, X, sr, am, mo, am, mo, e)
        la, lb = lift(m2, m, a), lift(m, m2, b)
        # the ring's stage: rank is an opaque constant, so by its equation
        c = rk(r2, m2, x); y = rankSup(r2, m2, *x); d = lambda q: App(C('Module.rank_def', q, m2), *x)
        return chain(l, T, a, (la, symm(l, T, la, a, lself(m2, m, a))), (lb, h), (b, lself(m, m2, b)), (y, d(r)), (c, symm(l, T, c, y, d(r2))))
    return tele(r, m, pf)

def tele(r, m, f):
    return Lam(Type(r), lambda R: Lam(Type(m), lambda X: Lam(App(C('Semiring', r), R), lambda s: Lam(App(C('AddCommMonoid', m), X), lambda a:
        Lam(App(C('Module', r, m), R, X, s, a), lambda o: f(R, X, s, a, o))))))

def toNat(w, c):
    """Cardinal.toNat applied, as Module.finrank has it"""
    N = C('Nat'); a = S(w); K = Card(w); one = S(Z); i2 = C('Nat.instMulZeroOneClass')
    i1 = App(C('instMulZeroOneClassOfSemiring', a), K, App(C('CommSemiring.toSemiring', a), K, C('Cardinal.commSemiring', w)))
    return App(C('DFunLike.coe', S(a), S(a), one), App(C('MonoidWithZeroHom', a, Z), K, N, i1, i2), K, Lam(K, lambda _: N),
        App(C('MonoidWithZeroHom.funLike', a, Z), K, N, i1, i2), C('Cardinal.toNat', w), c)

def finrank():
    r, m = P('u_1'), P('u_2'); ms = P('u_2_s'); m2 = M(m, ms); r2 = M(r, P('u_1_s')); N = C('Nat'); one = S(Z)
    fr = lambda a, b, x: App(C('Module.finrank', a, b), *x); rk = lambda a, b, x: App(C('Module.rank', a, b), *x)
    def pf(*x):
        a = rk(r, m, x); la = lift(m2, m, a); b = rk(r2, m2, x)
        h = App(C('Cardinal.toNat_lift', m2, m), a)      # toNat (lift a) = toNat a
        T, l = Card(m2), cl(m2)
        tn = Lam(T, lambda c: toNat(m2, c))
        k = congr(l, T, one, N, tn, la, b, chain(l, T, la, (a, lself(m2, m, a)), (b, App(C('Module.rank._stage', r, m, P('u_1_s'), ms), *x))))
        return chain(one, N, fr(r, m, x), (App(tn, la), symm(one, N, App(tn, la), fr(r, m, x), h)), (fr(r2, m2, x), k))
    return tele(r, m, pf)

# the constant: its proof, the theorem it is put after
T = {'Cardinal.lift': (lift_stage, 'Cardinal.mk_congr'), 'Cardinal.aleph0': (aleph0, 'Cardinal.lift_aleph0'),
     'Cardinal.instMul.mul_op': (op2('Cardinal.instMul.mul_op', 'Cardinal.lift_mul'), 'Cardinal.lift_mul'),
     'Cardinal.instAdd.add_op': (op2('Cardinal.instAdd.add_op', 'Cardinal.lift_add'), 'Cardinal.lift_add'),
     'Cardinal.instPowCardinal.pow_op': (op2('Cardinal.instPowCardinal.pow_op', 'Cardinal.lift_power'), 'Cardinal.lift_power'),
     'Cardinal.instLE.le_op': (le_op, 'Cardinal.lift_le'),
     'Cardinal.sum': (family('Cardinal.sum', 'Cardinal.lift_sum', 'u_1', 'u_2'), 'Cardinal.lift_sum'),
     'Cardinal.prod': (family('Cardinal.prod', 'Cardinal.lift_prod', 'u', 'u_1'), 'Cardinal.lift_prod'),
     'Module.rank': (rank, 'LinearEquiv.lift_rank_eq'), 'Module.finrank': (finrank, 'Module.finrank')}

L = [l.rstrip('\n') for l in open(need, encoding='utf-8')]
num = lambda k: max((int(m[1]) for m in (re.match(r'\(%s (\d+) ' % k, l) for l in L) if m), default=-1) + 1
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
    last.append((m[1], keep, emit(after, m[1] + '._stage', lps, int(m[3]), f())))
if needSelf:
    ps, ty, v = lift_self(); last.insert(0, (SELF, None, emit(selfAfter, SELF, ps, ty, v)))
order = [SELF] + list(T)
for n, keep, e in sorted(last, key=lambda x: order.index(x[0])):
    res.append(e[0]); res += (keep[1:] if keep else []) + e[1:]; done.append(n)
open(out, 'w', encoding='utf-8', newline='\n').write('\n'.join(res) + '\n')
print('proofs for', ', '.join(done))
