#!/bin/bash
# theorems.sh [expounder program]: EXPOUND_THEOREMS on a small export: which declarations are read for a theorem, by the
# constants in it and by what the checker uses without a name, and that a failure elsewhere does not count.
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
def E(e):                                # n: bound variable; ('S', l), ('C', name, l..), ('P'|'L', type, body), ('A', f, a..), ('lit', text)
    if e in exprs: return exprs[e]
    if isinstance(e, int): o = {'bvar': e}
    elif e[0] == 'S': o = {'sort': level(e[1])}
    elif e[0] == 'C': o = {'const': {'name': name(e[1]), 'us': [level(l) for l in e[2:]]}}
    elif e[0] in 'PL': o = {'forallE' if e[0] == 'P' else 'lam': {'name': 0, 'type': E(e[1]), 'body': E(e[2]), 'binderInfo': 'default'}}
    elif e[0] == 'lit': o = {'strVal': e[1]}
    else: f = E(e[1] if len(e) == 3 else e[:-1]); o = {'app': {'fn': f, 'arg': E(e[-1])}}
    exprs[e] = len(exprs); put({'ie': exprs[e], **o}); return exprs[e]
def head(n, lps, t): return {'name': name(n), 'levelParams': [name(l) for l in lps], 'type': E(t)}
def ind(n, lps, t, np, ni, ctors, rec=False, recs=()):
    ty = {**head(n, lps, t), 'numParams': np, 'numIndices': ni, 'isRec': rec, 'ctors': [name(c) for c, _, _ in ctors]}
    cs = [{**head(c, lps, u), 'induct': name(n), 'numParams': np, 'numFields': nf} for c, u, nf in ctors]
    put({'inductive': {'types': [ty], 'ctors': cs, 'recs': list(recs)}})
def val(kind, n, t, v): o = {**head(n, [], t), 'value': E(v)}; put({kind: {**o, 'hints': 'abbrev'} if kind == 'def' else o})
def axiom(n, t): put({'axiom': head(n, [], t)})
T, Pr = ('S', ('succ', '0')), ('S', '0')
Tu = ('S', ('succ', 'u')); Nat, Char, U, mk = ('C', 'Nat'), ('C', 'Char'), ('C', 'U'), ('C', 'U.mk')
ind('Nat', [], T, 0, 0, [('Nat.zero', Nat, 0), ('Nat.succ', ('P', Nat, Nat), 1)], True)
axiom('Char', T); axiom('Char.ofNat', ('P', Nat, Char))
Lu = ('C', 'List', 'u')
ind('List', ['u'], ('P', Tu, Tu), 1, 0, [('List.nil', ('P', Tu, ('A', Lu, 0)), 0), ('List.cons', ('P', Tu, ('P', 0, ('P', ('A', Lu, 1), ('A', Lu, 2)))), 2)], True)
ind('String', [], T, 0, 0, [('String.ofList', ('P', ('A', ('C', 'List', '0'), Char), ('C', 'String')), 1)])
u = ('S', 'u')
ind('Eq', ['u'], ('P', u, ('P', 0, ('P', 1, Pr))), 2, 1, [('Eq.refl', ('P', u, ('P', 0, ('A', ('C', 'Eq', 'u'), 1, 0, 0))), 0)])
mot, m0 = ('P', U, u), ('A', 0, mk)      # U.rec, the type's only recursor here
rec = {**head('U.rec', ['u'], ('P', mot, ('P', m0, ('P', U, ('A', 2, 0))))), 'numParams': 0, 'numIndices': 0, 'numMotives': 1, 'numMinors': 1, 'k': False,
       'rules': [{'ctor': name('U.mk'), 'nfields': 0, 'rhs': E(('L', mot, ('L', m0, 0)))}]}
ind('U', [], T, 0, 0, [('U.mk', U, 0)], recs=[rec])
def eq(a, b): return ('A', ('C', 'Eq', ('succ', '0')), U, a, b)
refl = ('A', ('C', 'Eq.refl', ('succ', '0')), U, mk)
for r in ('R', 'Q'):                     # two functions with an equation at U.mk, as an implemented recursor has
    val('def', r, ('P', U, U), ('L', U, 0)); val('thm', 'ImplAux.Iota.%s.mk' % r, eq(('A', ('C', r), mk), mk), refl)
val('def', 'unused', U, mk)
val('def', 'wrong', U, ('C', 'Nat.zero'))
val('def', 'text', ('C', 'String'), ('lit', 'a'))
val('thm', 'plain', eq(mk, mk), refl)
val('thm', 'byR', eq(('A', ('C', 'R'), mk), mk), refl)
val('def', 'viaWrong', U, ('C', 'wrong'))
open('x.ndjson', 'w', newline='\n').write('\n'.join([json.dumps({'meta': {'format': {'version': '3.1.0'}}})] + out) + '\n')
P
export EXPOUND_OUT=r.tsv; echo 'trusted x.ndjson' > x.list; printf 'text\nplain\n' > names
reads() {   # reads <EXPOUND_THEOREMS> <the declarations that must be read>
  EXPOUND_THEOREMS="$1" EXPOUND_HASHES=h "$exe" x.list > log || fail "$1" log
  got="$(grep -v ^export h | cut -f2 | sort | tr '\n' ' ')"; want="$(printf '%s\n' $2 | sort | tr '\n' ' ')"
  [ "$got" = "$want" ] || { echo "read: $got"; echo "want: $want"; fail "$1"; }
  EXPOUND_THEOREMS="$1" "$exe" --check x.ndjson > log; [ $? = "${3:-0}" ] || fail "$1: another exit code than ${3:-0}" log
  echo "$1: $(wc -w <<< "$2") declarations"
}
eq='Eq Eq.refl' u='U U.mk U.rec' text='text String String.ofList List List.nil List.cons Char Char.ofNat Nat Nat.zero Nat.succ'
reads plain "plain $eq $u"
reads byR "byR R ImplAux.Iota.R.mk $eq $u"
reads text "$text"
reads @names "plain $eq $u $text"
reads viaWrong "viaWrong wrong $u Nat Nat.zero Nat.succ" 1
"$exe" --check x.ndjson > log; [ $? = 1 ] || fail "without the option: exit code not 1" log
grep -q EXPOUND_THEOREMS log && fail "without the option: it is used" log
[ "$(grep '^F' r.tsv | cut -f3)" = wrong ] || fail "without the option: other failures" r.tsv
refused() { EXPOUND_THEOREMS="$1" "$exe" "$2" > log; [ $? = 2 ] && grep -qF "$3" log || fail "$1 on $2 is not refused" log; echo "refused: $3"; }
refused nowhere x.list 'the export has no declaration nowhere'
refused 'module M' x.list 'the export has no module M'
refused @absent x.list 'cannot read absent'
echo 'trusted A.sexp' > a.list; refused plain a.list 'the list has another file'
EXPOUND_THEOREMS='plain,optional byR,optional not.there' "$exe" x.list > log || fail "optional" log; grep -q ': 1 of the optional names are not there' log || fail "optional: not said" log
[ "$(EXPOUND_THEOREMS='module x' "$exe" x.list | grep -c 'EXPOUND_THEOREMS need 11 of ')" = 1 ] || fail "a module's theorems"
# EXPOUND_SPLIT: byR and what it uses are a module of their own, before the rest
printf 'x.ndjson#y\nx.ndjson#x\n' > s.list; mkdir d
EXPOUND_SPLIT=y=x:byR EXPOUND_THEOREMS=byR,plain EXPOUND_DERIVATION_DIR=d "$exe" s.list > log || fail "split" log
grep -q '^y: 7 decls, 7 ok' log && grep -q '^x: 2 decls, 2 ok' log && [ -s d/y.deriv ] && [ -s d/x.deriv ] || fail "split: not two modules of 7 and 2 declarations" log
split() { EXPOUND_SPLIT="$1" "$exe" x.list > log; [ $? = 2 ] && grep -qF "$2" log || fail "split $1 is not refused" log; echo "refused: $2"; }
split y=x:nowhere 'x has no declaration nowhere'; split y=z:byR 'the export has no module z'; split x=x:byR 'module x is there already'
echo ok
