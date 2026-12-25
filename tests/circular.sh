#!/bin/bash
# circular.sh [expounder program]: no proof rests on itself through a rule of the checker. ImplAux.NatOp.ble_zz and early are proofs that a rule could
# close which rests on them; a program built without the guard makes these circles and must refuse them when it writes the derivation. A structure
# without its constructor is a failure. SCAN=<program> [SEMANTIC=<the checkers' folder>]: src/scan.c (and sem_derivs.py) find both in finished derivations.
here="$(cd "$(dirname "$0")" && pwd)"
exe="$(cd "$(dirname "${1:-$here/../expounder.exe}")" && pwd)/$(basename "${1:-expounder.exe}")"
py=; for q in python3 python; do "$q" -c "" 2>/dev/null && { py=$q; break; }; done; [ -n "$py" ] || { echo "no Python 3"; exit 2; }
tmp="$(mktemp -d)"; trap 'rm -rf "$tmp"' EXIT; cd "$tmp" || exit 1
fail() { echo "FAILED: $1"; [ -f "$2" ] && tail -15 "$2"; exit 1; }
"$py" - <<'P' || exit 1
import json
out, names, levels, exprs = [], {'': 0}, {'0': 0}, {}
def put(o): out.append(json.dumps(o))
def name(s):
    if s not in names:
        a, _, b = s.rpartition('.'); p = name(a); names[s] = len(names); put({'in': names[s], 'str': {'pre': p, 'str': b}})
    return names[s]
def level(l):                            # '0', a parameter, ('succ', l)
    if l not in levels:
        o = {'succ': level(l[1])} if isinstance(l, tuple) else {'param': name(l)}; levels[l] = len(levels); put({'il': levels[l], **o})
    return levels[l]
def E(e):                                # n: bound variable; ('S', l), ('C', name, l..), ('P'|'L', type, body), ('A', f, a..), ('nat', text)
    if e in exprs: return exprs[e]
    if isinstance(e, int): o = {'bvar': e}
    elif e[0] == 'S': o = {'sort': level(e[1])}
    elif e[0] == 'C': o = {'const': {'name': name(e[1]), 'us': [level(l) for l in e[2:]]}}
    elif e[0] == 'nat': o = {'natVal': e[1]}
    elif e[0] in 'PL': o = {'forallE' if e[0] == 'P' else 'lam': {'name': 0, 'type': E(e[1]), 'body': E(e[2]), 'binderInfo': 'default'}}
    else: f = E(e[1] if len(e) == 3 else e[:-1]); o = {'app': {'fn': f, 'arg': E(e[-1])}}
    exprs[e] = len(exprs); put({'ie': exprs[e], **o}); return exprs[e]
def head(n, lps, t): return {'name': name(n), 'levelParams': [name(l) for l in lps], 'type': E(t)}
def ind(n, lps, t, np, ni, ctors, rec=False):
    ty = {**head(n, lps, t), 'numParams': np, 'numIndices': ni, 'isRec': rec, 'ctors': [name(c) for c, _, _ in ctors]}
    put({'inductive': {'types': [ty], 'ctors': [{**head(c, lps, u), 'induct': name(n), 'numParams': np, 'numFields': nf} for c, u, nf in ctors], 'recs': []}})
def val(kind, n, t, v): o = {**head(n, [], t), 'value': E(v)}; put({kind: {**o, 'hints': 'abbrev'} if kind == 'def' else o})
T, Pr, one = ('S', ('succ', '0')), ('S', '0'), ('succ', '0')
Nat, U, mk = ('C', 'Nat'), ('C', 'U'), ('C', 'U.mk'); zero = ('C', 'Nat.zero'); n1 = ('A', ('C', 'Nat.succ'), zero)
ind('Nat', [], T, 0, 0, [('Nat.zero', Nat, 0), ('Nat.succ', ('P', Nat, Nat), 1)], True)
u = ('S', 'u')
ind('Eq', ['u'], ('P', u, ('P', 0, ('P', 1, Pr))), 2, 1, [('Eq.refl', ('P', u, ('P', 0, ('A', ('C', 'Eq', 'u'), 1, 0, 0))), 0)])
ind('U', [], T, 0, 0, [('U.mk', U, 0)])
def eq(A, a, b): return ('A', ('C', 'Eq', one), A, a, b)
def refl(A, a): return ('A', ('C', 'Eq.refl', one), A, a)
ble = 'ImplAux.NatOp.ble'
val('opaque', ble, ('P', Nat, ('P', Nat, Nat)), ('L', Nat, ('L', Nat, n1)))
one1, zz = eq(Nat, ('nat', '1'), ('nat', '1')), refl(Nat, ('nat', '1'))
for t in ('ss', 'sz', 'zs'): val('thm', ble + '_' + t, one1, zz)      # the rule goes by their names
for t in ('ss', 'sz', 'zs'): zz = ('A', ('L', one1, zz), ('C', ble + '_' + t))
# not true of the opaque constant: only the rule that rests on it could prove it. It uses the three others, so all four are there
# when its proof is checked
val('thm', ble + '_zz', eq(Nat, ('A', ('C', ble), ('nat', '0'), ('nat', '0')), ('nat', '1')), zz)
val('def', 'R', ('P', U, U), ('L', U, 0)); Rmk = ('A', ('C', 'R'), mk)
val('thm', 'early', eq(U, Rmk, mk), refl(U, mk))
val('thm', 'ImplAux.Iota.R.mk', eq(U, Rmk, mk), ('C', 'early'))
val('thm', 'byNat', eq(Nat, ('A', ('C', ble), ('nat', '1'), ('nat', '2')), ('nat', '1')), refl(Nat, ('nat', '1')))
val('def', 'usesU', ('P', U, U), ('L', U, 0))
def write(f, out): open(f, 'w', newline='\n').write('\n'.join([json.dumps({'meta': {'format': {'version': '3.1.0'}}})] + out) + '\n')
write('x.ndjson', out)
def bare(l):                             # U without its constructor, as a level file leaves it when nothing uses that
    o = json.loads(l)
    if 'inductive' in o and o['inductive']['types'][0]['name'] == names['U']: o['inductive']['ctors'] = []
    return json.dumps(o)
def true(l):                             # with ble a definition, so that ble_zz has a proof
    o = json.loads(l)
    return json.dumps({'def': {**o['opaque'], 'hints': 'abbrev'}} if 'opaque' in o else o)
write('g.ndjson', [true(l) for l in out])
write('u.ndjson', [bare(l) for l in out if not any(k in l for k in ('"thm"', '"opaque"'))])
P
echo x.ndjson > x.list; echo u.ndjson > u.list; echo g.ndjson > g.list
run() { rm -rf "$2"; mkdir "$2"; EXPOUND_DERIVATION_DIR=$2 EXPOUND_OUT=$2.tsv EXPOUND_THREADS=$3 "$1" ${4:-x.list} > $2.log || fail "$2: it stops" $2.log; }
for t in 1 3; do
  run "$exe" d$t $t; [ "$(grep '^F' d$t.tsv | cut -f3,5)" = "ImplAux.NatOp.ble_zz	proof does not prove the statement" ] || fail "$t threads: other failures" d$t.tsv
done
echo "with the guard: no rule for ble_zz, whose proof is wrong without it; early is right"
(cd "$here/.." && OUT="$tmp/open.exe" bash build.sh -DTEST_UNGUARDED > "$tmp/build.log" 2>&1) || fail "no program without the guard" build.log
run ./open.exe o 3
[ "$(grep '^F' o.tsv | cut -f3 | sort | tr '\n' ' ')" = "ImplAux.NatOp.ble_zz early " ] || fail "without the guard: other failures" o.tsv
grep -q 'ble_zz.*circular: the rule nat of ImplAux.NatOp.ble rests on ImplAux.NatOp.ble_zz, which is this declaration' o.tsv || fail "ble_zz: not refused as circular" o.tsv
grep -q 'early.*circular: the rule eqn of R rests on ImplAux.Iota.R.mk, which comes after this declaration' o.tsv || fail "early: not refused as circular" o.tsv
echo "without it: both circles refused"
run "$exe" s 1 u.list
grep -q 'U.*a structure without its constructor U.mk' s.tsv || fail "a structure without its constructor is taken" s.log
echo "a structure without its constructor: refused"
[ -n "$SCAN" ] || { echo "ok (no SCAN: finished derivations not tried)"; exit; }
run "$exe" g 1 g.list; grep '^F' g.tsv && fail "a declaration of the good export fails" g.log
cp -r g c1; cp -r g c2
"$py" - <<'P' || exit 1
import re
b = open('g/g.deriv', 'rb').read()
m = re.search(rb'\(d "byNat" [^\x00-\x1f]*?\) (\d+)\)', b)      # its place made the first of all: the theorems of the rule nat come after it
open('c1/g.deriv', 'wb').write(b[:m.start(1)] + b'%0*d' % (len(m[1]), 1) + b[m.end(1):])
i = b.index(b'(i "U" ind'); j = b.index(b'"U.mk"', i); assert j - i < 40
open('c2/g.deriv', 'wb').write(b[:j] + b'"U.mq"' + b[j + 6:])
P
for d in g c1 c2; do echo $d/g.deriv > $d.lst; "$SCAN" $d.s $d.lst && CONSTS=1 "$SCAN" $d.s $d.lst || fail "scan $d"; done
[ "$(wc -l < g.s.wrong.tsv)" = 1 ] || fail "scan: a good derivation is refused" g.s.wrong.tsv
grep -q 'byNat.*circular: it rests on ImplAux.NatOp.ble_[a-z]*, which comes after it (fact [0-9]*, rule nat of ImplAux.NatOp.ble)' c1.s.wrong.tsv || fail "scan: no circle found" c1.s.wrong.tsv
grep -q 'U	a structure without its constructor U.mq' c2.s.wrong.tsv || fail "scan: the constructor is not missed" c2.s.wrong.tsv
if [ -n "$SEMANTIC" ]; then
  sem() { "$py" "$SEMANTIC/sem_derivs.py" --check --derivs $1 --list g.list --scan $1.s > $1.txt 2>&1; }
  sem g || fail "sem_derivs.py: a good set is refused" g.txt
  sem c1 && fail "sem_derivs.py: a circle is taken"; grep -q 'circular' c1.txt || fail "sem_derivs.py: another reason" c1.txt
  sem c2 && fail "sem_derivs.py: a structure without its constructor is taken"; grep -q 'without its constructor' c2.txt || fail "sem_derivs.py: another reason" c2.txt
fi
echo ok
