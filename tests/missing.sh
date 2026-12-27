#!/bin/bash
# missing.sh [expounder program] [scan program]: derivs.py calls no set complete that the checkers would refuse. A step without a reason (made with a program
# built so that it finds none for the constant noReason) fails the declaration by name, and nothing of it is written; the same with several threads. Types that
# --needed does not list are left out; one that it lists and that has no constructor fails. derivs_check.py finds what is wrong in finished derivations.
here="$(cd "$(dirname "$0")" && pwd)"; full() { echo "$(cd "$(dirname "$1")" && pwd)/$(basename "$1")"; }
exe="$(full "${1:-$here/../expounder.exe}")"; scan="$(full "${2:-$here/../scan.exe}")"; [ -x "$scan" ] || { echo "no scan program: build.sh"; exit 2; }
py=; for q in python3 python; do "$q" -c "" 2>/dev/null && { py=$q; break; }; done; [ -n "$py" ] || { echo "no Python 3"; exit 2; }
tmp="$(mktemp -d)"; trap 'rm -rf "$tmp"' EXIT; cd "$tmp" || exit 1; unset ${!EXPOUND_@}; export PYTHONUTF8=1; fail() { echo "FAILED: $1"; [ -f "$2" ] && tail -15 "$2"; exit 1; }
(cd "$here/.." && NOSOLVER=1 OUT="$(cygpath -m "$tmp" 2>/dev/null || echo "$tmp")/none.exe" SCANOUT="$(cygpath -m "$tmp" 2>/dev/null || echo "$tmp")/s.exe" BOUNDSOUT="$(cygpath -m "$tmp" 2>/dev/null || echo "$tmp")/b.exe" bash build.sh -DTEST_NO_REASON > "$tmp/build.log" 2>&1) || fail "no program that finds no reason" build.log
cat > A.sexp <<'P'
((L 0 zero) (L 1 succ 0)
(E 0 sort 1) (E 1 const "U" ()) (E 2 const "U.mk" ()) (E 3 pi 0 0) (E 4 bvar 0) (E 5 lam 0 4) (E 6 const "noReason" ()) (E 7 app 6 1)
(E 8 sort 0) (E 9 const "P" ()) (E 10 app 6 0)
(ind "U" () 0 0 0 ("U.mk") 0) (ctor "U.mk" () 1 "U" 0 0)
(def "noReason" () 3 5 abbrev)
(def "fails" () 7 2 abbrev)
(E 11 const "fails" ())
(def "usesIt" () 7 11 abbrev)
(def "good" () 1 2 abbrev)
(E 20 const "Dep" ()) (E 21 const "V" ()) (E 22 const "W" ()) (E 23 const "X" ()) (E 24 const "Two" ())
(E 30 pi 20 21) (E 31 pi 21 22) (E 32 pi 20 23) (E 33 pi 20 24)
(def "Dep" () 0 1 abbrev)
(ind "V" () 0 0 0 ("V.mk") 0) (ctor "V.mk" () 30 "V" 0 1)
(ind "W" () 0 0 0 ("W.mk") 0) (ctor "W.mk" () 31 "W" 0 1)
(ind "Two" () 0 0 0 ("Two.a" "Two.b") 0) (ctor "Two.a" () 24 "Two" 0 0) (ctor "Two.b" () 33 "Two" 0 1)
(ind "X" () 0 0 0 ("X.mk") 0) (ctor "X.mk" () 32 "X" 0 1)
)
P
echo A.sexp > l; : > same.txt; printf 'U\nU.mk\nnoReason\ngood\n' > few; { cat few; printf 'fails\nusesIt\n'; } > all; { cat few; echo X; } > x
D() { local o=$1 e=$2; shift 2; "$py" -I "$here/../tools/derivs.py" --exe "$e" --scan "$scan" --bounds "$here/../bounds.exe" --mode ${MODE:-zfc} --list l --same same.txt --out $o --parts 1 --jobs 1 --heap 500 --stop 400 "$@" > $o.txt 2>&1; }
for MODE in lean no-universes zfc; do D g_$MODE "$exe" --needed all || fail "$MODE: a good set" g_$MODE.txt; grep -q '^complete' g_$MODE.txt || fail "$MODE: not said" g_$MODE.txt; done; MODE=zfc
D b ./none.exe --needed all && fail "a step without a reason is taken" b.txt
grep -q '^A: fails: no reason: the derivation has 1 steps without one: U == noReason U\|^A: fails: no reason: the derivation has 1 steps without one: .*noReason' b.txt || fail "not named" b.txt
grep -q '^A: usesIt: unknown constant fails' b.txt || fail "what uses it" b.txt; grep -q '^not complete: 2 needed' b.txt || fail "not counted" b.txt
D c ./none.exe --needed few || fail "nothing that is needed fails" c.txt; grep -q missing c/work/p1.0.rule.tsv && fail "a step without a reason in the file"
for n in 1 3; do EXPOUND_MODE=zfc EXPOUND_THREADS=$n EXPOUND_DERIVATION=t$n.deriv EXPOUND_OUT=t$n.tsv ./none.exe l > t$n.log; [ "$(grep -c '^F.*no reason' t$n.tsv)" = 1 ] || fail "$n threads" t$n.tsv; done
echo "a step without a reason: the declaration fails by name"
for t in V W Two X; do grep -q "	$t	" g_zfc/work/p1.0.decl.tsv && fail "$t is there without its constructor"; done; grep -q '4 inductive types left out' g_zfc/work/p1.0.log || fail "not said what is left out" g_zfc/work/p1.0.log
D y "$exe" --needed x && fail "X is needed and has no constructor" y.txt; grep -q 'A: X: .*constructor X.mk' y.txt || fail "X: not named" y.txt
D z "$exe" || fail "without a list all are there" z.txt
echo "types without a constructor: left out if not needed, else refused"
C() { "$py" -I "$here/../tools/derivs_check.py" --scan "$scan" --exe "$exe" --mode $1 --derivs $2 --list l --tables k --jobs 1 > c.txt 2>&1; }
C zfc z/derivs || fail "derivs_check.py: a good set" c.txt; head -1 z/derivs/A.bnd | grep -qx "(m \"size-bounds\" 1)" || fail "bounds: the rule is not said"
C lean z/derivs && fail "derivs_check.py: another mode" c.txt; grep -q 'the rule for the levels is size-bounds 1, not lean-universes 1' c.txt || fail "derivs_check.py: another reason" c.txt
"$py" -I - <<'P'
import os
b = open('z/derivs/A.deriv', 'rb').read()
for d, x, y in (('m', b'\x05delta', b'\x07missing'), ('n', b'"X.mk"', b'"X.mq"'), ('o', b'(d "Dep"', b'(d "Deq"')):
    if d == 'm':                                        # one rule's name replaced: its steps have no reason then
        i = next(i for r in (b'delta', b'conv', b'unfold', b'const', b'sort') for i in [b.find(bytes([len(r)]) + r)] if i > 0); c = b[:i] + b'\x07missing' + b[i + 1 + b[i]:]
    else: assert x in b; c = b.replace(x, y, 1)
    os.makedirs(d); open(d + '/A.deriv', 'wb').write(c)
P
C zfc m && fail "derivs_check.py: missing"; grep -q '^A: [0-9]* steps without a reason (fact' c.txt || fail "derivs_check.py: missing, another reason" c.txt
C zfc n && fail "derivs_check.py: constructor"; grep -q '^A: X: a structure without its constructor' c.txt || fail "derivs_check.py: constructor, another reason" c.txt
C zfc o && fail "derivs_check.py: undeclared"; grep -q '^A: names Dep, which no module declares' c.txt || fail "derivs_check.py: undeclared, another reason" c.txt
mkdir w; cp z/derivs/A.deriv w; C zfc w && fail "derivs_check.py: no bounds"; grep -q '^A: no bounds of the levels' c.txt || fail "derivs_check.py: no bounds, another reason" c.txt
echo A > w/bounds.lst; ROUNDS=1 "$here/../bounds.exe" w > w.txt 2>&1 && fail "bounds: one round is taken as settled"; grep -q 'not settled after 1 rounds, [0-9]* declarations still change: no file is written' w.txt || fail "bounds: another reason" w.txt
echo A > o/bounds.lst; "$here/../bounds.exe" o > o.txt 2>&1 && fail "bounds: a constant that is not declared"; grep -q 'uses of constants that no declaration before them is of' o.txt || fail "bounds: undeclared, another reason" o.txt
[ -e w/A.bnd ] && fail "bounds: a file though it did not settle"
echo "finished derivations: each of these found"; echo ok
