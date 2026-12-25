#!/bin/bash
# variables.sh SCAN [expounder program]: a new variable's number is not one that its own type names. The code checker reads variables by position and
# would not see it, the kernel checker names them by number and refuses the declaration. The proof below projects from a proof: the motive's variable h : W p q
# has a body that names p alone, so the number above p's, q's, looks free. Then the finished derivation with that number: src/scan.c finds it.
here="$(cd "$(dirname "$0")" && pwd)"; abs() { echo "$(cd "$(dirname "$1")" && pwd)/$(basename "$1")"; }
[ -f "$1" ] || { echo "usage: variables.sh SCAN [expounder program]"; exit 2; }; scan="$(abs "$1")"; exe="$(abs "${2:-$here/../expounder.exe}")"
py=; for q in python3 python; do "$q" -c "" 2>/dev/null && { py=$q; break; }; done; [ -n "$py" ] || { echo "no Python 3"; exit 2; }
tmp="$(mktemp -d)"; trap 'rm -rf "$tmp"' EXIT; cd "$tmp" || exit 1; fail() { echo "FAILED: $1"; [ -f "$2" ] && tail -15 "$2"; exit 1; }
"$py" - <<'P' || exit 1
import json
out = [json.dumps({'meta': {'format': {'version': '3.1.0'}}})]; put = lambda o: out.append(json.dumps(o))
for i, (p, s) in enumerate([(0, 'W'), (1, 'mk'), (0, 't'), (1, 'rec'), (0, 'u')], 1): put({'in': i, 'str': {'pre': p, 'str': s}})
ex = [{'sort': 0}, {'bvar': 0}, {'bvar': 1}, {'bvar': 2}, {'const': {'name': 1, 'us': []}}, {'sort': 1}, {'bvar': 3}, {'const': {'name': 2, 'us': []}}]
def add(o): ex.append(o); return len(ex) - 1
app = lambda f, a: add({'app': {'fn': f, 'arg': a}}); bind = lambda k, t, b: add({k: {'name': 0, 'type': t, 'body': b, 'binderInfo': 'default'}}); pi = lambda t, b: bind('forallE', t, b); lam = lambda t, b: bind('lam', t, b)
W = pi(0, pi(0, 0)); mk = pi(0, pi(0, pi(2, app(app(4, 3), 2))))        # structure W (p q : Prop) : Prop where fst : p
h = app(app(4, 1), 2); t = pi(0, pi(0, pi(h, 2))); v = lam(0, lam(0, lam(h, add({'proj': {'typeName': 1, 'idx': 0, 'struct': 1}}))))      # fun q p (h : W p q) => h.1
d = lambda n, ty: {'name': n, 'levelParams': [], 'type': ty}
# W.rec : (p q : Prop) (M : W p q -> Sort u) (m : (fst : p) -> M (mk p q fst)) (t : W p q) : M t
put({'il': 1, 'param': 5}); minor = pi(3, app(2, app(app(app(7, 6), 3), 1))); wpq = app(app(4, 2), 1); motive = pi(wpq, 5)
rec = pi(0, pi(0, pi(motive, pi(minor, pi(app(app(4, 6), 3), app(3, 1)))))); rhs = lam(0, lam(0, lam(motive, lam(minor, lam(6, app(2, 1))))))
for i, e in enumerate(ex): put({'ie': i, **e})
put({'inductive': {'types': [{**d(1, W), 'numParams': 2, 'numIndices': 0, 'isRec': False, 'ctors': [2]}], 'ctors': [{**d(2, mk), 'induct': 1, 'numParams': 2, 'numFields': 1}], 'recs': [{**d(4, rec), 'levelParams': [5], 'numParams': 2, 'numIndices': 0, 'numMotives': 1, 'numMinors': 1, 'k': False, 'rules': [{'ctor': 2, 'nfields': 1, 'rhs': rhs}]}]}})
put({'thm': {**d(3, t), 'value': v}}); open('g.ndjson', 'w', newline='\n').write('\n'.join(out) + '\n')
P
echo g.ndjson > g.list; mkdir g b
EXPOUND_IMPLEMENTATIONS=1 EXPOUND_DERIVATION_DIR=g EXPOUND_OUT=g.tsv EXPOUND_THREADS=1 "$exe" g.list > g.log || fail "it stops" g.log
grep '^[FT]' g.tsv && fail "a declaration fails" g.log
"$exe" --text g/g.deriv > g.txt; grep -q '^(t [0-9]* var 4 ' g.txt || fail "no variable of number 4: another motive than expected" g.txt
"$py" - <<'P' || exit 1
b = open('g/g.deriv', 'rb').read(); i = b.rfind(b'\x12\x08'); assert i > 0      # the last variable of number 4, the motive's, made 3 (written doubled, for the sign)
open('b/g.deriv', 'wb').write(b[:i + 1] + b'\x06' + b[i + 2:])
P
for x in g b; do echo $x/g.deriv > $x.lst; "$scan" $x.s $x.lst || fail "scan $x"; done
[ "$(wc -l < g.s.wrong.tsv)" = 1 ] || fail "scan: a good derivation is refused" g.s.wrong.tsv
grep -q '^g	t	two variables of number 3, .* which names one of type Sort' b.s.wrong.tsv && [ "$(wc -l < b.s.wrong.tsv)" = 2 ] || fail "scan: the clash is not found" b.s.wrong.tsv
echo ok
