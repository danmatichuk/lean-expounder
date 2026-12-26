#!/usr/bin/env python3
"""make_small.py: writes tests/small/good/*.ndjson and tests/small/bad/*.ndjson, small exports in Lean's format that the
expounder must accept and reject (tests/arena.sh tests/small runs them), and tests/rule/, a type for each line of the rules for the universe
levels, with what each mode must say (tests/rule.sh). No recursors: they are not what is tested here."""
import json, os
here = os.path.dirname(os.path.abspath(__file__))

class Export:
    def __init__(self): self.lines, self.names, self.levels, self.exprs = [], {'': 0}, {'0': 0}, {}
    def put(self, o): self.lines.append(json.dumps(o, separators=(',', ':'), sort_keys=True))
    def name(self, s):
        if s not in self.names:
            pre, _, last = s.rpartition('.'); p = self.name(pre)
            self.names[s] = i = len(self.names); self.put({'in': i, 'str': {'pre': p, 'str': last}})
        return self.names[s]
    def level(self, l):                      # '0', a parameter's name, ('succ', l), ('max', l, l)
        if l not in self.levels:
            o = {'succ': self.level(l[1])} if l[0] == 'succ' else {'max': [self.level(l[1]), self.level(l[2])]} if isinstance(l, tuple) else {'param': self.name(l)}
            self.levels[l] = i = len(self.levels); self.put({'il': i, **o})
        return self.levels[l]
    def expr(self, e):                       # int: bvar; ('sort', l); ('const', c, l...); ('pi'|'lam', type, body); ('app', f, a...); ('proj', s, i, e)
        if e in self.exprs: return self.exprs[e]
        if isinstance(e, int): o = {'bvar': e}
        elif e[0] == 'sort': o = {'sort': self.level(e[1])}
        elif e[0] == 'const': o = {'const': {'name': self.name(e[1]), 'us': [self.level(l) for l in e[2:]]}}
        elif e[0] in ('pi', 'lam'): o = {'forallE' if e[0] == 'pi' else 'lam': {'binderInfo': 'default', 'name': self.name('x'), 'type': self.expr(e[1]), 'body': self.expr(e[2])}}
        elif e[0] == 'proj': o = {'proj': {'typeName': self.name(e[1]), 'idx': e[2], 'struct': self.expr(e[3])}}
        else:
            f = e[:-1] if len(e) > 3 else e[1]; o = {'app': {'fn': self.expr(f), 'arg': self.expr(e[-1])}}
        self.exprs[e] = i = len(self.exprs); self.put({'ie': i, **o}); return i
    def head(self, n, lps, t): return {'name': self.name(n), 'levelParams': [self.name(l) for l in lps], 'type': self.expr(t)}
    def ind(self, n, lps, t, np, ni, ctors, rec=False):
        ty = {**self.head(n, lps, t), 'all': [self.name(n)], 'ctors': [self.name(c[0]) for c in ctors], 'isRec': rec, 'isReflexive': False, 'isUnsafe': False, 'numIndices': ni, 'numNested': 0, 'numParams': np}
        cs = [{**self.head(c, lps, ct), 'cidx': k, 'induct': self.name(n), 'isUnsafe': False, 'numFields': nf, 'numParams': np} for k, (c, ct, nf) in enumerate(ctors)]
        self.put({'inductive': {'types': [ty], 'ctors': cs, 'recs': []}})
    def quot(self, n, kind, lps, t): self.put({'quot': {**self.head(n, lps, t), 'kind': kind}})
    def thm(self, n, lps, t, v): h = self.head(n, lps, t); self.put({'thm': {**h, 'value': self.expr(v), 'all': [h['name']]}})
    def define(self, n, lps, t, v): h = self.head(n, lps, t); self.put({'def': {**h, 'value': self.expr(v), 'all': [h['name']], 'hints': 'abbrev', 'safety': 'safe'}})
    def write(self, path):
        os.makedirs(os.path.dirname(path), exist_ok=True)
        meta = {'meta': {'exporter': {'name': 'make_small.py', 'version': '1'}, 'format': {'version': '3.1.0'}, 'lean': {'githash': '', 'version': '4.35.0'}}}
        with open(path, 'w', encoding='utf-8', newline='\n') as f: f.write(json.dumps(meta, separators=(',', ':')) + '\n' + '\n'.join(self.lines) + '\n')

P0 = ('sort', '0'); U = ('sort', 'u'); V = ('sort', 'v')
def C(c, *l): return ('const', c) + l
def A(f, *a): return ('app', f) + a
def pi(*ts):
    r = ts[-1]
    for t in reversed(ts[:-1]): r = ('pi', t, r)
    return r
def lam(*ts):
    r = ts[-1]
    for t in reversed(ts[:-1]): r = ('lam', t, r)
    return r
R = pi(0, 1, P0)                             # a -> a -> Prop below a
def Q(a, r, l='u'): return A(C('Quot', l), a, r)

EQ = (['u'], pi(U, 0, 1, P0), pi(U, 0, A(C('Eq', 'u'), 1, 0, 0)))
QUOT = {
    'Quot': ('type', ['u'], pi(U, R, U)),
    'Quot.mk': ('ctor', ['u'], pi(U, R, 1, Q(2, 1))),
    'Quot.lift': ('lift', ['u', 'v'], pi(U, R, V, pi(2, 1), pi(3, 4, A(4, 1, 0), A(C('Eq', 'v'), 4, A(3, 2), A(3, 1))), Q(4, 3), 3)),
    'Quot.ind': ('ind', ['u'], pi(U, R, pi(Q(1, 0), P0), pi(2, A(1, A(C('Quot.mk', 'u'), 3, 2, 0))), Q(3, 2), A(2, 0))),
}
def quotFile(path, eq=EQ, more=None, **change):
    x = Export(); x.ind('Eq', eq[0], eq[1], 2, 1, [('Eq.refl', eq[2], 0)])
    q = dict(QUOT); q.update({k.replace('_', '.'): v for k, v in change.items()})
    for n, (k, lps, t) in q.items(): x.quot(n, k, lps, t)
    if more: more(x)
    x.write(os.path.join(here, 'small', path + '.ndjson'))
quotFile('good/quot')
quotFile('bad/quot-type', Quot=('type', ['u'], pi(U, pi(0, 1, U), U)))
quotFile('bad/quot-type-prop', Quot=('type', ['u'], pi(U, R, P0)))
quotFile('bad/quot-mk', Quot_mk=('ctor', ['u'], pi(U, R, Q(1, 0))))
quotFile('bad/quot-lift-no-condition', Quot_lift=('lift', ['u', 'v'], pi(U, R, V, pi(2, 1), Q(3, 2), 2)))
quotFile('bad/quot-lift-weak-condition', Quot_lift=('lift', ['u', 'v'], pi(U, R, V, pi(2, 1), pi(3, 4, A(4, 1, 0), A(C('Eq', 'v'), 4, A(3, 2), A(3, 2))), Q(4, 3), 3)))
quotFile('bad/quot-lift-levels', Quot_lift=('lift', ['v', 'u'], QUOT['Quot.lift'][2]))
quotFile('bad/quot-ind', Quot_ind=('ind', ['u'], pi(U, R, pi(Q(1, 0), P0), Q(2, 1), A(1, 0))))
quotFile('bad/quot-other-name', more=lambda x: x.quot('Quot.wrong', 'ind', [], pi(P0, 0)))
quotFile('bad/quot-eq-other', eq=(['u'], pi(U, 0, 1, ('sort', ('succ', '0'))), EQ[2]))

# structures that are propositions: S is a proof's type, B a type with data, K : B -> Prop
def propStruct(path, fields, field, ty):
    x = Export(); x.ind('T', [], P0, 0, 0, [('T.intro', C('T'), 0)]); x.ind('B', [], ('sort', ('succ', '0')), 0, 0, [('B.a', C('B'), 0), ('B.b', C('B'), 0)])
    x.ind('K', [], pi(C('B'), P0), 0, 1, [('K.a', A(C('K'), C('B.a')), 0)])
    x.ind('S', [], P0, 0, 0, [('S.mk', pi(*fields, C('S')), len(fields))])
    (x.thm if path.find('data-') < 0 else x.define)('S.field', [], pi(C('S'), ty), lam(C('S'), ('proj', 'S', field, 0)))
    x.write(os.path.join(here, 'small', path + '.ndjson'))
B, T, K = C('B'), C('T'), C('K')
propStruct('good/proj-proof', [T, T], 1, T)
propStruct('good/proj-after-proof', [T, A(C('K'), C('B.a'))], 1, A(K, C('B.a')))
propStruct('good/proj-after-unused-data', [B, T], 1, T)
propStruct('bad/proj-data-first', [B, T], 0, B)
propStruct('bad/proj-after-used-data', [B, A(K, 0)], 1, A(K, ('proj', 'S', 0, 0)))
propStruct('bad/proj-third-after-used-data', [B, A(K, 0), T], 2, T)
def dataAfterWalk():
    # the projection to the proof comes first; the one to the data must be refused all the same
    x = Export(); x.ind('T', [], P0, 0, 0, [('T.intro', C('T'), 0)]); x.ind('B', [], ('sort', ('succ', '0')), 0, 0, [('B.a', B, 0), ('B.b', B, 0)])
    x.ind('S', [], P0, 0, 0, [('S.mk', pi(B, T, C('S')), 2)])
    x.thm('S.t', [], pi(C('S'), T), lam(C('S'), ('proj', 'S', 1, 0))); x.define('S.b', [], pi(C('S'), B), lam(C('S'), ('proj', 'S', 0, 0)))
    x.write(os.path.join(here, 'small', 'bad/proj-data-after-proof.ndjson'))
dataAfterWalk()

# the rules for the levels: each case in a file of its own, and in expected.tsv whether the modes lean, no-universes and zfc take it (y or n).
# Lean's levels are the lowest, so a type said to be larger than there is wrong for lean where it is an equation, and right for the other two
rule = []
def S(l, n=1): return S(('succ', l), n - 1) if n else l
def M(a, b): return ('max', a, b)
def Ty(l): return ('sort', S(l))
def case(name, want, what, f): x = Export(); f(x); x.write(os.path.join(here, 'rule', name + '.ndjson')); rule.append((name, *want, what))
def typeIs(name, want, what, lps, ps, t, sort, more=None):   # the type t, below the parameters ps, is in the sort
    def f(x):
        if more: more(x)
        x.define('c', lps, pi(*ps, sort), lam(*ps, t))
    case(name, want, what, f)
def indIs(name, want, what, lps, ps, sort, nf, *fields):     # an inductive type of one constructor; its own name with the parameters is written T(k), k binders below them
    case(name, want, what, lambda x: x.ind('T', lps, pi(*ps, sort), len(ps), 0, [('T.mk', pi(*ps, *fields, T_(len(fields), lps, ps)), nf)], any('T' in str(q) for q in fields)))
def T_(k, lps, ps): return A(C('T', *lps), *range(len(ps) - 1 + k, k - 1, -1)) if ps else C('T', *lps)
a, b = 'a', 'b'; Prop = P0; I1 = Ty('0'); ab = [a, b]
typeIs('sort', 'yyy', 'Type : Type 1', [], [], I1, Ty(S('0')))
typeIs('sort-in-itself', 'nnn', 'Type : Type', [], [], I1, I1)
typeIs('larger-sort', 'nyy', 'A : Type (a+1), for A : Type a', [a], [Ty(a)], 0, Ty(S(a)))
typeIs('smaller-sort', 'nnn', 'A : Type a, for A : Type (a+1)', [a], [Ty(S(a))], 0, Ty(a))
typeIs('all-prop', 'yyy', '(x : A) -> p x : Prop, for A : Type a', [a], [Ty(a), pi(0, Prop)], pi(1, A(1, 0)), Prop)
typeIs('arrow-max', 'yyn', 'A -> B : Type (max a b)', ab, [Ty(a), Ty(b)], pi(1, 1), Ty(M(a, b)))
typeIs('arrow-succ', 'nyy', 'A -> B : Type (max (a+1) b)', ab, [Ty(a), Ty(b)], pi(1, 1), Ty(M(S(a), b)))
typeIs('arrow-below', 'yyy', 'A -> Type a : Type (a+1), the domain below the codomain', [a], [Ty(a)], pi(0, Ty(a)), Ty(S(a)))
typeIs('pi-max', 'ynn', '(x : A) -> F x : Type (max a b)', ab, [Ty(a), pi(0, Ty(b))], pi(1, A(1, 0)), Ty(M(a, b)))
typeIs('pi-succ', 'nyy', '(x : A) -> F x : Type (max (a+1) b)', ab, [Ty(a), pi(0, Ty(b))], pi(1, A(1, 0)), Ty(M(S(a), b)))
typeIs('predicates', 'yyn', 'A -> Prop : Type a', [a], [Ty(a)], pi(0, Prop), Ty(a))
typeIs('predicates-succ', 'nyy', 'A -> Prop : Type (a+1)', [a], [Ty(a)], pi(0, Prop), Ty(S(a)))
typeIs('prop-domain', 'yyy', 'p -> A : Type a, for p : Prop', [a], [Prop, Ty(a)], pi(1, 1), Ty(a))
case('sub-codomain', 'nyy', 'F : A -> Type 1, for F : A -> Type', lambda x: x.define('c', [a], pi(Ty(a), pi(0, I1), pi(1, Ty(S('0')))), lam(Ty(a), pi(0, I1), 0)))
case('sub-domain', 'nnn', 'F : Type -> A, for F : Type 1 -> A', lambda x: x.define('c', [a], pi(Ty(a), pi(Ty(S('0')), 1), pi(I1, 2)), lam(Ty(a), pi(Ty(S('0')), 1), 0)))
case('fun', 'yyy', 'fun x : A => x', lambda x: x.define('c', [a], pi(Ty(a), 0, 1), lam(Ty(a), 0, 0)))
case('fun-domain', 'nnn', 'fun x : p => q with p a proof, no type', lambda x: x.thm('c', [], pi(Prop, 0, Prop, 0, 1), lam(Prop, 0, Prop, 0, A(('lam', 2, 1), 2))))
indIs('structure-function', 'yyn', 'structure (A : Type a) : Type a, field A -> A', [a], [Ty(a)], Ty(a), 1, pi(0, 1))
indIs('structure-function-succ', 'yyy', 'the same in Type (a+1)', [a], [Ty(a)], Ty(S(a)), 1, pi(0, 1))
indIs('structure-family', 'yny', 'structure : Type (a+1), fields X : Type a, F X, for F : Type a -> Type (a+1)', [a], [pi(Ty(a), Ty(S(a)))], Ty(S(a)), 2, Ty(a), A(1, 0))
indIs('structure-carrier', 'yyy', 'structure : Type (a+1), fields X : Type a, F X, for F : Type a -> Type a', [a], [pi(Ty(a), Ty(a))], Ty(S(a)), 2, Ty(a), A(1, 0))
indIs('structure-small', 'nnn', 'structure : Type a, field X : Type a', [a], [], Ty(a), 1, Ty(a))
indIs('pairs', 'yny', 'structure : Type (max a b), fields x : A, F x', ab, [Ty(a), pi(0, Ty(b))], Ty(M(a, b)), 2, 1, A(1, 0))
indIs('pairs-plain', 'yyy', 'structure : Type (max a b), fields A, B', ab, [Ty(a), Ty(b)], Ty(M(a, b)), 2, 1, 1)
indIs('subtype', 'yyy', 'structure : Type a, fields x : A, p x', [a], [Ty(a), pi(0, Prop)], Ty(a), 2, 1, A(1, 0))
indIs('trees-max', 'ynn', 'trees in Type (max a b), labels x : A, branching F x', ab, [Ty(a), pi(0, Ty(b))], Ty(M(a, b)), 2, 1, pi(A(1, 0), T_(2, ab, [0, 0])))
indIs('trees-succ', 'yyy', 'trees in Type (max a (b+1))', ab, [Ty(a), pi(0, Ty(b))], Ty(M(a, S(b))), 2, 1, pi(A(1, 0), T_(2, ab, [0, 0])))
case('nat', 'yyy', 'Nat : Type', lambda x: x.ind('N', [], I1, 0, 0, [('N.z', C('N'), 0), ('N.s', pi(C('N'), C('N')), 1)], True))
case('list', 'yyy', 'List A : Type a', lambda x: x.ind('L', [a], pi(Ty(a), Ty(a)), 1, 0, [('L.nil', pi(Ty(a), A(C('L', a), 0)), 0), ('L.cons', pi(Ty(a), 0, A(C('L', a), 1), A(C('L', a), 2)), 2)], True))
case('index', 'yyy', 'a family in Type, indexed by Type 1', lambda x: x.ind('F', [], pi(Ty(S('0')), I1), 0, 1, [('F.mk', A(C('F'), I1), 0)]))
case('acc', 'yyy', 'Acc r x : Prop, for r on A : Type a', lambda x: x.ind('Acc', [a], pi(Ty(a), pi(0, 1, Prop), 1, Prop), 2, 1,
    [('Acc.intro', pi(Ty(a), pi(0, 1, Prop), 1, pi(2, A(2, 0, 1), A(C('Acc', a), 4, 3, 1)), A(C('Acc', a), 3, 2, 1)), 2)], True))
def quotIs(name, want, sort):
    def f(x):
        x.ind('Eq', EQ[0], EQ[1], 2, 1, [('Eq.refl', EQ[2], 0)])
        for n, (k, lps, t) in QUOT.items(): x.quot(n, k, lps, t)
        x.define('c', [a], pi(Ty(a), pi(0, 1, P0), sort), lam(Ty(a), pi(0, 1, P0), Q(1, 0, S(a))))
    case(name, want, 'Quot r : ' + ('Type a' if want == 'yyy' else 'Type (a+1)') + ', for r on A : Type a', f)
quotIs('quot', 'yyy', Ty(a)); quotIs('quot-succ', 'nyy', Ty(S(a)))
with open(os.path.join(here, 'rule', 'expected.tsv'), 'w', encoding='utf-8', newline='\n') as f:
    f.write('case\tlean\tno-universes\tzfc\twhat\n' + ''.join('\t'.join(r) + '\n' for r in rule))
