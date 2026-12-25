#!/usr/bin/env python3
"""make_small.py: writes tests/small/good/*.ndjson and tests/small/bad/*.ndjson, small exports in Lean's format that the
expounder must accept and reject (tests/arena.sh tests/small runs them). No recursors: they are not what is tested here."""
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
    def level(self, l):                      # '0', a parameter's name, ('succ', l)
        if l not in self.levels:
            o = {'succ': self.level(l[1])} if isinstance(l, tuple) else {'param': self.name(l)}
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
    def ind(self, n, lps, t, np, ni, ctors):
        ty = {**self.head(n, lps, t), 'all': [self.name(n)], 'ctors': [self.name(c[0]) for c in ctors], 'isRec': False, 'isReflexive': False, 'isUnsafe': False, 'numIndices': ni, 'numNested': 0, 'numParams': np}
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
