"""small_export.py DIR [NAME]: a small proof for test_small.sh, as Lean's export (x.ndjson, x.modules) and as a round's input (in/*.sexp, from.list).
Propositions over a type of any level, with proofs in their fields: X (implemented, no projection functions, as WellFounded in Lean), W (not
implemented, two fields), V (implemented, with projection functions), the same over a type of the fixed level 1 (X1, W1, V1), and all under OAI., where
rounds add height parameters: to those with a fixed level. The theorems of B
and C project out of proofs of them. The input has two modules more than the export: New.impl.sexp, which C's needs,
and Extra.impl.sexp, which nobody needs.
NAME: this theorem of B gets a longer proof, and the export so other numbers from there on (test_reuse.sh)."""
import json, os, sys
D = sys.argv[1]; CH = sys.argv[2:]; os.makedirs(D + '/in', exist_ok=True)
one = ('succ', '0'); T, Pr, u, v = ('S', one), ('S', '0'), 'u', 'v'; Tu = ('S', ('succ', u))
def P(*a): return a[0] if len(a) == 1 else ('P', a[0], P(*a[1:]))
def L(*a): return a[0] if len(a) == 1 else ('L', a[0], L(*a[1:]))
A = lambda *a: ('A',) + a
pr = lambda k: P(k, Pr); all_ = lambda a, r: P(a, A(r + 1, 0))   # r's type over the type k; forall x : a, r x
class Nd:                                                        # Lean's export
    def __init__(s): s.out, s.n, s.l, s.e = [json.dumps({'meta': {'format': {'version': '3.1.0'}}})], {'': 0}, {'0': 0}, {}
    def put(s, o): s.out.append(json.dumps(o))
    def name(s, x):
        if x not in s.n:
            a, _, b = x.rpartition('.'); p = s.name(a); s.n[x] = len(s.n); s.put({'in': s.n[x], 'str': {'pre': p, 'str': b}})
        return s.n[x]
    def lev(s, x):
        if x not in s.l: o = {'succ': s.lev(x[1])} if isinstance(x, tuple) else {'param': s.name(x)}; s.l[x] = len(s.l); s.put({'il': s.l[x], **o})
        return s.l[x]
    def ex(s, e):
        if e in s.e: return s.e[e]
        if isinstance(e, int): o = {'bvar': e}
        elif e[0] == 'S': o = {'sort': s.lev(e[1])}
        elif e[0] == 'C': o = {'const': {'name': s.name(e[1]), 'us': [s.lev(l) for l in e[2:]]}}
        elif e[0] in 'PL': o = {'forallE' if e[0] == 'P' else 'lam': {'name': 0, 'type': s.ex(e[1]), 'body': s.ex(e[2]), 'binderInfo': 'default'}}
        elif e[0] == 'J': o = {'proj': {'typeName': s.name(e[1]), 'idx': e[2], 'struct': s.ex(e[3])}}
        else: f = s.ex(e[1] if len(e) == 3 else e[:-1]); o = {'app': {'fn': f, 'arg': s.ex(e[-1])}}
        s.e[e] = len(s.e); s.put({'ie': s.e[e], **o}); return s.e[e]
    def head(s, n, lp, t): return {'name': s.name(n), 'levelParams': [s.name(l) for l in lp], 'type': s.ex(t)}
    def val(s, k, n, lp, t, x): o = {**s.head(n, lp, t), 'value': s.ex(x)}; s.put({k: {**o, 'hints': 'abbrev'} if k == 'def' else o})
    def axiom(s, n, t): s.put({'axiom': s.head(n, [], t)})
    def ind(s, n, lp, t, nf, tm, rec, ni=0, c='.mk'):
        lr, tr, rhs = rec; nm = s.name(n + c)
        s.put({'inductive': {'types': [{**s.head(n, lp, t), 'numParams': 2, 'numIndices': ni, 'isRec': False, 'ctors': [nm]}],
            'ctors': [{**s.head(n + c, lp, tm), 'induct': s.name(n), 'numParams': 2, 'numFields': nf}],
            'recs': [] if 'V' in n else [{**s.head(n + '.rec', lr, tr), 'numParams': 2, 'numIndices': ni, 'numMotives': 1, 'numMinors': 1, 'k': ni > 0, 'rules': [{'ctor': nm, 'nfields': nf, 'rhs': s.ex(rhs)}]}]}})
class Sx:                                                        # a module file of a round's input
    def __init__(s): s.out, s.l, s.e = [], {}, {}
    def lev(s, x):
        if x not in s.l: t = 'zero' if x == '0' else 'succ %d' % s.lev(x[1]) if isinstance(x, tuple) else 'param "%s"' % x; s.l[x] = len(s.l); s.out.append('(L %d %s)' % (s.l[x], t))
        return s.l[x]
    def ex(s, e):
        if e in s.e: return s.e[e]
        if isinstance(e, int): t = 'bvar %d' % e
        elif e[0] == 'S': t = 'sort %d' % s.lev(e[1])
        elif e[0] == 'C': t = 'const "%s" (%s)' % (e[1], ' '.join(str(s.lev(l)) for l in e[2:]))
        elif e[0] in 'PL': t = '%s %d %d' % ('pi' if e[0] == 'P' else 'lam', s.ex(e[1]), s.ex(e[2]))
        else: f = s.ex(e[1] if len(e) == 3 else e[:-1]); t = 'app %d %d' % (f, s.ex(e[-1]))
        s.e[e] = len(s.e); s.out.append('(E %d %s)' % (s.e[e], t)); return s.e[e]
    def head(s, n, lp, t): i = s.ex(t); return '"%s" (%s) %d' % (n, ' '.join('"%s"' % l for l in lp), i)
    def val(s, k, n, lp, t, x): h = s.head(n, lp, t); s.out.append('(%s %s %d%s)' % (k, h, s.ex(x), ' abbrev' if k == 'def' else ''))
    def axiom(s, n, t): s.out.append('(axiom %s)' % s.head(n, [], t))
    def ind(s, n, lp, t, nf, tm, rec, ni=0, c='.mk'):
        lr, tr, rhs = rec; s.out.append('(ind %s 2 %d ("%s") 0)' % (s.head(n, lp, t), ni, n + c)); s.out.append('(ctor %s "%s" 2 %d)' % (s.head(n + c, lp, tm), n, nf))
        h = s.head(n + '.rec', lr, tr); s.out.append('(rec %s 2 %d 1 1 %d (("%s" %d %d)))' % (h, ni, ni > 0, n + c, nf, s.ex(rhs)))
def eq(o):                                                       # the checker makes equations itself
    S = ('S', u); e = lambda *a: A(('C', 'Eq', u), *a); r = lambda *a: A(('C', 'Eq.refl', u), *a); M = P(1, e(2, 1, 0), ('S', v))
    o.ind('Eq', [u], P(S, 0, 1, Pr), 0, P(S, 0, e(1, 0, 0)), ([v, u], P(S, 0, M, A(0, 1, r(2, 1)), 3, e(4, 3, 0), A(3, 1, 0)), L(S, 0, M, A(0, 1, r(2, 1)), 0)), 1, '.refl')
def types(o, q, nd):
    for K, nf, lp in [(k, n, l) for l in ([u], []) for k, n in (('X', 1), ('W', 2), ('V', 2))]:
        Tu = ('S', ('succ', u if lp else one)); n = q + K + ('' if lp else '1'); c = lambda x, *l: ('C', n + x) + l; t = P(Tu, pr(0), Pr); impl = K != 'W'
        F = lambda d: [all_(d + i, d - 1 + i) for i in range(nf)]          # the fields' types, r being variable d - 1
        tm = P(Tu, pr(0), *F(1), A(c('', *lp), nf + 1, nf)); fs = range(nf - 1, -1, -1)
        minor = P(*F(2), A(nf, A(c('.mk', *lp), nf + 2, nf + 1, *fs)))
        tr = P(Tu, pr(0), P(A(c('', *lp), 1, 0), ('S', v)), minor, A(c('', *lp), 3, 2), A(2, 0)); lr = [v] + lp
        rhs = L(Tu, pr(0), P(A(c('', *lp), 1, 0), ('S', v)), minor, *F(3), A(nf, *fs))
        if K == 'V':
            k = lambda d: P(all_(d, d - 1), all_(d + 1, d), 2); I = L(Tu, pr(0), P(Pr, k(2), 1)); mk = L(Tu, pr(0), *F(1), Pr, k(4), A(0, 3, 2))
        else: I = L(Tu, pr(0), all_(1, 0)); mk = L(Tu, pr(0), all_(1, 0), 0)
        if nd or not impl: o.ind(n, lp, t, nf, tm, (lr, tr, rhs))
        if impl:
            p = 'Impl.' if nd else ''; o.val('def', p + n, lp, t, I); o.val('thm', p + n + '.mk', lp, tm, mk)
            if K == 'X': o.val('def', p + n + '.rec', lr, tr, L(Tu, pr(0), P(A(c('', *lp), 1, 0), ('S', v)), minor, A(c('', *lp), 3, 2), A(1, 0)))
            else:
                for i, f in enumerate('hg'):
                    ty = P(Tu, pr(0), A(c('', *lp), 1, 0), all_(2, 1))
                    if nd: o.val('thm', n + '.' + f, lp, ty, L(Tu, pr(0), A(c('', *lp), 1, 0), ('J', n, i, 0)))
                    o.val('thm', p + n + '.' + f, lp, ty, L(Tu, pr(0), A(c('', *lp), 1, 0), A(0, all_(2, 1), L(all_(2, 1), all_(3, 2), 1 - i))))
LV = lambda n, l: () if n[-1] == '1' else (l,)
def get(n, l, a, r, w, x, fty, nd):
    """w.1 x (V, W: w.2 x) for w : n.{l} a r; fty(d): the field's type under d binders more"""
    if nd: return A(('J', n, 0 if 'X' in n else 1, w), x)
    if 'V' in n: return A(('C', n + '.g', *LV(n, l)), a, r, w, x)
    return A(('C', n + '.rec', '0', *LV(n, l)), a, r, L(A(('C', n, *LV(n, l)), a, r), fty(1)), L(fty(0), 0) if 'X' in n else L(fty(0), fty(1), 0), w, x)
Tr = P(Pr, 0, 1); N = ('C', 'N'); S1 = T; r1 = L(T, Tr); big = lambda n: A(('C', n, *LV(n, one)), S1, r1)
field1 = lambda d: P(T, A(r1, 0))
for nd in (True, False):
    mods = []; o = Nd()
    for m in 'A', 'B', 'New', 'Extra', 'C':
        if m in ('New', 'Extra') and nd: continue
        o = o if nd else Sx(); had = len(o.out)
        if m == 'Extra': o.val('thm', 'Extra.unused', [], P(Pr, 0, 1), L(Pr, 0, 0))
        for q in '', 'OAI.':
            if m == 'A':
                if not q: eq(o); o.axiom('N', T); o.val('def', 'Two', [], ('S', ('succ', one)), T)
                types(o, q, nd)
            for K in 'X', 'W', 'V', 'X1', 'W1', 'V1':
                n = q + K; c = ('C', n, *LV(n, u)); lp = [u] if K[-1] != '1' else []; Tk = ('S', ('succ', u if lp else one))
                if m == 'B':
                    t, x = P(Tk, pr(0), A(c, 1, 0), 2, A(2, 0)), L(Tk, pr(0), A(c, 1, 0), 2, get(n, u, 3, 2, 1, 0, lambda d: all_(3 + d, 2 + d), nd))
                    o.val('thm', q + 'get' + K, lp, t, A(L(t, 0), x) if q + 'get' + K in CH else x)
                if m == 'New': o.val('thm', 'New.' + q + 'use' + K, [], P(big(n), Tr), L(big(n), get(n, one, S1, r1, 0, N, field1, nd)))
                if m == 'C':
                    o.val('thm', q + 'use' + K, [], P(big(n), Tr), L(big(n), get(n, one, S1, r1, 0, N, field1, nd) if nd else A(('C', 'New.' + q + 'use' + K), 0)))
                    o.val('thm', q + 'by' + K, [], P(big(n), Tr), L(big(n), A(('C', q + 'get' + K, *LV(n, one)), S1, r1, 0, N)))
        f = m + ('.impl' if m in ('New', 'Extra', 'C') else '') + '.sexp'
        if not nd: open(D + '/in/' + f, 'w', newline='\n').write('(\n' + '\n'.join(o.out) + '\n)\n'); mods.append(f)
        else:
            mods.append('module ' + m); back = {i: x for x, i in o.n.items()}
            for l in o.out[had:]:
                j = json.loads(l)
                for k in ('def', 'thm', 'axiom'):
                    if k in j: mods.append(' ' + back[j[k]['name']])
                if 'inductive' in j: mods += [' ' + back[x['name']] for k in ('types', 'ctors', 'recs') for x in j['inductive'][k]]
    if nd: open(D + '/x.ndjson', 'w', newline='\n').write('\n'.join(o.out) + '\n'); open(D + '/x.modules', 'w', newline='\n').write('\n'.join(mods) + '\n')
    else: open(D + '/from.list', 'w', newline='\n').writelines(os.path.abspath(D).replace('\\', '/') + '/in/' + f + '\n' for f in mods)
