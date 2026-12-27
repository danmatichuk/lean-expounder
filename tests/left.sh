#!/bin/bash
# left.sh [expounder program]: a structure S whose level file has two level parameters where the export has one. The round's modules have S and its
# constructor. With the recursor in them, everything fits. Without it (nothing needs it), the level file must name the export's as left out, and a file that
# does not is refused, unless a list of needed names does not have it. Also: a module that is only read for later ones ("trusted") keeps to that list.
here="$(cd "$(dirname "$0")" && pwd)"; exe="$(cd "$(dirname "${1:-$here/../expounder.exe}")" && pwd)/$(basename "${1:-expounder.exe}")"
py=; for q in python3 python; do "$q" -c "" 2>/dev/null && { py=$q; break; }; done; [ -n "$py" ] || { echo "no Python 3"; exit 2; }
tmp="$(mktemp -d)"; trap 'rm -rf "$tmp"' EXIT; cd "$tmp" || exit 1; unset ${!EXPOUND_@}; fail() { echo "FAILED: $1"; [ -f "$2" ] && tail -8 "$2"; exit 1; }
"$py" - <<'P' || exit 1
import json
S = lambda l: ('sort', l); s = lambda l: ('succ', l)
def pi(*a): return a[0] if len(a) == 1 else ('pi', a[0], pi(*a[1:]))
def lam(*a): return a[0] if len(a) == 1 else ('lam', a[0], lam(*a[1:]))
def app(f, *a):
    for x in a: f = ('app', f, x)
    return f
def decls(us, sort):          # S (a : Type u) : <sort>, mk : a -> S a, and the recursor
    T, mk = ('const', 'S', us), ('const', 'S.mk', us); A = S(s('u')); mot = pi(app(T, 0), S('v')); mn = pi(1, app(1, app(mk, 2, 0)))
    r = pi(A, mot, mn, app(T, 2), app(2, 0)); rhs = lam(A, mot, mn, 2, app(1, 0))
    one = ('const', 'S.rec', ('v',) + us)
    return (us, pi(A, sort)), (us, pi(A, 0, app(T, 1))), (('v',) + us, r, rhs), (('v',) + us, lam(A, mot, mn, app(T, 2), app(one, 3, 2, 1, 0)), r)
class W:
    def __init__(w, sexp): w.x, w.t, w.o, w.n = sexp, {}, [], {'': 0}
    def name(w, c):
        if c not in w.n:
            a, _, b = c.rpartition('.'); p = w.name(a); w.n[c] = len(w.n); w.o.append(json.dumps({'in': w.n[c], 'str': {'pre': p, 'str': b}}))
        return w.n[c]
    def put(w, k, key, f):
        if (k, key) not in w.t: v = f(); w.t[k, key] = i = sum(1 for q in w.t if q[0] == k); w.o.append('(%s %d %s)' % (k, i, v) if w.x else json.dumps({'il' if k == 'L' else 'ie': i, **v}))
        return w.t[k, key]
    def lev(w, l):
        if l == '0':
            if not w.x: return 0
            return w.put('L', l, lambda: 'zero')
        if not w.x: w.t.setdefault(('L', '0'), 0)
        if isinstance(l, str): return w.put('L', l, lambda: 'param "%s"' % l if w.x else {'param': w.name(l)})
        a = [w.lev(x) for x in l[1:]]
        return w.put('L', l, lambda: ' '.join([l[0]] + [str(x) for x in a]) if w.x else {l[0]: a[0] if len(a) == 1 else a})
    def ex(w, e):
        if isinstance(e, int): return w.put('E', e, lambda: 'bvar %d' % e if w.x else {'bvar': e})
        if e[0] == 'sort': a = w.lev(e[1]); return w.put('E', e, lambda: 'sort %d' % a if w.x else {'sort': a})
        if e[0] == 'const': a = [w.lev(l) for l in e[2]]; return w.put('E', e, lambda: 'const "%s" (%s)' % (e[1], ' '.join(map(str, a))) if w.x else {'const': {'name': w.name(e[1]), 'us': a}})
        a, b = w.ex(e[1]), w.ex(e[2])
        if w.x: return w.put('E', e, lambda: '%s %d %d' % (e[0], a, b))
        return w.put('E', e, lambda: {'app': {'fn': a, 'arg': b}} if e[0] == 'app' else {'forallE' if e[0] == 'pi' else 'lam': {'name': 0, 'type': a, 'body': b, 'binderInfo': 'default'}})
def export(D):
    w = W(False); T, M, R, F = D; h = lambda n, lp, t: {'name': w.name(n), 'levelParams': [w.name(l) for l in lp], 'type': w.ex(t)}; m, S_ = w.name('S.mk'), w.name('S')
    t, c, r = h('S', *T), h('S.mk', *M), h('S.rec', *R[:2]); rh = w.ex(R[2])
    w.o.append(json.dumps({'inductive': {'types': [{**t, 'numParams': 1, 'numIndices': 0, 'isRec': False, 'ctors': [m]}], 'ctors': [{**c, 'induct': S_, 'numParams': 1, 'numFields': 1}],
        'recs': [{**r, 'numParams': 1, 'numIndices': 0, 'numMotives': 1, 'numMinors': 1, 'k': False, 'rules': [{'ctor': m, 'nfields': 1, 'rhs': rh}]}]}}))
    v = w.ex(F[1]); w.o.append(json.dumps({'def': {**h('elim', F[0], F[2]), 'value': v, 'hints': 'abbrev'}}))
    e = w.ex(S('0')); w.o.append(json.dumps({'def': {'name': w.name('last'), 'levelParams': [], 'type': w.ex(S(s('0'))), 'value': e, 'hints': 'abbrev'}}))
    open('x.ndjson', 'w').write('\n'.join([json.dumps({'meta': {'format': {'version': '3.1.0'}}})] + w.o) + '\n'); open('x.modules', 'w').write('module A\n S\n S.mk\n S.rec\n elim\nmodule B\n last\n')
def module(f, D, rec):
    w = W(True); T, M, R, F = D; q = lambda lp: '(%s)' % ' '.join('"%s"' % l for l in lp)
    w.o.append('(ind "S" %s %d 1 0 ("S.mk") 0)' % (q(T[0]), w.ex(T[1]))); w.o.append('(ctor "S.mk" %s %d "S" 1 1)' % (q(M[0]), w.ex(M[1])))
    if rec:
        a, b = w.ex(R[1]), w.ex(R[2]); w.o.append('(rec "S.rec" %s %d 1 0 1 1 0 (("S.mk" 1 %d)))' % (q(R[0]), a, b)); a, b = w.ex(F[2]), w.ex(F[1]); w.o.append('(def "elim" %s %d %d abbrev)' % (q(F[0]), a, b))
    open(f, 'w').write('(\n' + '\n'.join(w.o) + '\n)\n')
export(decls(('u',), S(s('u')))); two = decls(('u', 'w'), S(s(('max', 'u', 'w')))); module('All.sexp', two, True); module('Few.sexp', two, False)
P
mkdir all few; mv All.sexp all/A.sexp; mv Few.sexp few/A.sexp; echo x.ndjson > x.list; echo 'trusted x.ndjson' > t.list; printf 'S\nS.mk\nlast\n' > need.txt; { cat need.txt; echo S.rec; } > more.txt; export EXPOUND_OUT=r.tsv
"$exe" x.list > x.log && ! grep -q '^[FT]' r.tsv || { grep '^[FT]' r.tsv; fail "the export itself" x.log; }
EXPOUND_HASHES=x.hash "$exe" t.list > x.log || fail "the export's hashes" x.log
write() { echo "trusted $1/A.sexp" > w.list; EXPOUND_LEVELS_FROM=x.ndjson EXPOUND_LEVELS_HASHES=x.hash EXPOUND_LEVELS_OUT=$1.levels.ndjson "$exe" w.list > w.log || fail "writing the level file" w.log; }
write all; grep -q '"without"' all.levels.ndjson && fail "with the recursor: something is left out" w.log
EXPOUND_LEVELS=all.levels.ndjson "$exe" x.list > a.log || fail "with the recursor: not read" a.log; grep '^[FT]' r.tsv && fail "with the recursor" a.log
echo "recursor with the type's level parameters: fits, and checks"
write few; grep -q '^level file: 2 declarations of the export left out' w.log || fail "not S.rec and what uses it" w.log; grep -v '^{"without"' few.levels.ndjson > old.levels.ndjson
EXPOUND_LEVELS=few.levels.ndjson "$exe" x.list > f.log || fail "refused" f.log; grep '^[FT]' r.tsv && fail "without the recursor" f.log; grep -q '^A: 2 decls, 2 ok' f.log || fail "not only the type and its constructor" f.log
echo "recursor that the round does not have: left out, with the definition that uses it"
EXPOUND_LEVELS=old.levels.ndjson "$exe" x.list > o.log && fail "a file that does not say so is taken" o.log; grep -q 'the level file does not go with the export: 2 declarations .*: S.rec elim' o.log || fail "another reason" o.log
EXPOUND_LEVELS=old.levels.ndjson EXPOUND_NEEDED=more.txt "$exe" x.list > o.log && fail "taken, though S.rec is needed" o.log
echo "refused: a level file that does not name it"
EXPOUND_LEVELS=few.levels.ndjson EXPOUND_NEEDED=more.txt "$exe" x.list > m.log; grep -q 'S.rec: FAIL the level file has no levels for it' m.log || fail "needed, and left out: no failure" m.log
echo "needed, and left out: fails"
sed 's/^{"without":\[/&1,/' few.levels.ndjson > no.levels.ndjson; EXPOUND_LEVELS=no.levels.ndjson "$exe" x.list > n.log && fail "a name that is declared, or nowhere, is taken" n.log
grep -q 'named as left out' n.log || fail "another reason" n.log
# a definition that is not needed, in a module that is only read for the next one
printf 'trusted x.ndjson#A\nx.ndjson#B\n' > two.list; EXPOUND_NEEDED=need.txt "$exe" two.list > two.log || fail "the second module" two.log; grep -q '^A: 3 decls' two.log || fail "a trusted module: elim was read" two.log
echo "a trusted module: only what is needed"
# derivs.py in two runs, the second of which reads A again: S.rec, needed and left out, is one failure
printf 'x.ndjson#A\nx.ndjson#B\n' > d.list; : > same.txt; "$py" "$here/../tools/derivs.py" --exe "$exe" --list d.list --levels few.levels.ndjson --needed more.txt --same same.txt --mode lean --parts 2 --jobs 1 --heap 500 --stop 400 --out d > d.log 2>&1 && fail "derivs.py: S.rec is needed" d.log; grep -q "^A: S.rec: the level file has no levels for it" d.log || fail "derivs.py: S.rec is not named" d.log
[ "$(cut -f1-3 d/failures.tsv)" = "$(printf 'F\tA\tS.rec')" ] && grep -q '; 1 fail, 0 timeouts' d.log && [ $(ls d/work/p?.0.tsv | wc -l) = 2 ] || fail "derivs.py: failures" d.log
grep -q 'S.rec' d/work/p2.0.tsv || fail "the second run does not read A again: this tests nothing" d.log
echo "derivs.py: a failure that two runs meet counts once"; echo ok
