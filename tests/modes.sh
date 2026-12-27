#!/bin/bash
# modes.sh [expounder program] [scan program]: a derivation names the rule for its levels in its first record, once: every kind of file that the
# program writes, those that --post makes, a derivation that is extended; and what must be refused. SOLVER=<program>: its switches, too.
# SEMANTIC=<the checkers' folder>: sem_derivs.py on sets with one rule, two rules and none.
here="$(cd "$(dirname "$0")" && pwd)"
full() { echo "$(cd "$(dirname "$1")" && pwd)/$(basename "$1")"; }
exe="$(full "${1:-$here/../expounder.exe}")"; scan="$(full "${2:-$here/../scan.exe}")"
py=; for q in python3 python; do "$q" -c "" 2>/dev/null && { py=$q; break; }; done; [ -n "$py" ] || { echo "no Python 3"; exit 2; }
tmp="$(mktemp -d)"; trap 'rm -rf "$tmp"' EXIT; cd "$tmp" || exit 1
unset ${!EXPOUND_@} ${!MLCHECK_@}; export EXPOUND_OUT=r.tsv
fail() { echo "FAILED: $1"; [ -f "$2" ] && tail -15 "$2"; exit 1; }
no() {   # no TEXT COMMAND...: it stops, and says TEXT
  local t=$1; shift; env "$@" > no.log 2>&1 && fail "taken: $*" no.log; grep -q -- "$t" no.log || fail "another reason: $*" no.log; }
L='(m "lean-universes" 1)'; S='(m "limit-stages" 1)'; Z='(m "size-bounds" 1)'
module() { cat <<Y
(
(L 0 zero)
(E 0 sort 0)
(E 1 bvar 0)
(E 2 bvar 1)
(E 3 pi 1 2)
(E 4 pi 0 3)
(E 5 lam 1 1)
(E 6 lam 0 5)
(E 7 bvar 2)
(E 8 pi 2 7)
(E 9 pi 3 8)
(E 10 pi 0 9)
(E 11 lam 3 1)
(E 12 lam 0 11)
(thm "$1" () 4 6)
(thm "$2" () 10 12)
(E 13 const "$1" ())
(thm "$3" () 4 13)
)
Y
}
module a b e > A.sexp; module c d f > B.sexp; printf '(\n)\n' > E.sexp; printf '%s\n' A.sexp B.sexp E.sexp > all.list; echo A.sexp > a.list; printf '%s\n' A.sexp B.sexp > ab.list
run() { local d=$1; shift; rm -rf $d; mkdir $d; env "$@" EXPOUND_DERIVATION_DIR=$d "$exe" all.list > $d.log 2>&1 || fail "$*" $d.log; grep -q ' 0 fail' $d.log || fail "$*: fails" $d.log; }
first() {   # first ENTRY FILE...: binary, the entry right after the marker, no other
  "$py" - "$@" <<'P' || exit 1
import sys
e = sys.argv[1].encode()
for f in sys.argv[2:]:
    b = open(f, 'rb').read()
    if not b.startswith(b'\xffMLCB3\x02' + bytes([len(e)]) + e) or b.count(b'(m "') != 1: sys.exit('FAILED: %s: the entry %s' % (f, sys.argv[1]))
P
}
"$exe" --modes | tr -d '\r' | cut -f1 | tr '\n' ' ' | grep -qx 'lean no-universes zfc ' || fail "--modes"
run none; run lean EXPOUND_MODE=lean; run off EXPOUND_STAGES=0; run stages EXPOUND_STAGES=1; run nou EXPOUND_MODE=no-universes; run both EXPOUND_MODE=no-universes EXPOUND_STAGES=1
run zfc EXPOUND_MODE=zfc; run strict EXPOUND_STAGES=1 EXPOUND_STRICT=1; first "$Z" zfc/*.deriv strict/*.deriv; for f in A B E; do cmp zfc/$f.deriv strict/$f.deriv || exit 1; done
first "$L" none/*.deriv lean/*.deriv off/*.deriv; first "$S" stages/*.deriv nou/*.deriv both/*.deriv
for f in A B E; do for x in none off; do cmp $x/$f.deriv lean/$f.deriv || exit 1; done; for x in stages both; do cmp $x/$f.deriv nou/$f.deriv || exit 1; done; done
[ "$(wc -c < lean/E.deriv)" = 30 ] || fail "a module without declarations"
run text EXPOUND_MODE=no-universes EXPOUND_DERIVATION_FORMAT=text
for f in A B E; do [ "$(head -1 text/$f.deriv | tr -d '\r')" = "$S" ] && [ "$(grep -c '^(m ' text/$f.deriv)" = 1 ] || fail "text: $f"; "$exe" --text nou/$f.deriv | cmp - text/$f.deriv || fail "--text $f"; done
echo "every file: the entry first, once"
no 'no such mode' EXPOUND_MODE=zfg "$exe" all.list; no 'EXPOUND_STAGES=1 says another' EXPOUND_MODE=lean EXPOUND_STAGES=1 "$exe" all.list
no 'EXPOUND_STAGES=0 says another' EXPOUND_MODE=no-universes EXPOUND_STAGES=0 "$exe" all.list; no 'EXPOUND_STRICT=1 says another' EXPOUND_MODE=no-universes EXPOUND_STRICT=1 "$exe" all.list
no 'EXPOUND_STRICT=0 says another' EXPOUND_MODE=zfc EXPOUND_STRICT=0 "$exe" all.list; no 'EXPOUND_STRICT without EXPOUND_STAGES' EXPOUND_STRICT=1 "$exe" all.list
mkdir n; for v in EXPOUND_DERIVATION=n/x EXPOUND_DERIVATION_DIR=n; do no 'EXPOUND_STAGE_NEED: no derivations' EXPOUND_MODE=no-universes EXPOUND_STAGE_NEED=need $v "$exe" all.list; done
EXPOUND_MODE=no-universes EXPOUND_STAGE_NEED=need "$exe" all.list > need.log || fail "EXPOUND_STAGE_NEED without derivations" need.log
if [ -n "$SOLVER" ]; then
  no 'no such mode' EXPOUND_MODE=zfg "$SOLVER" all.list; no 'MLCHECK_RL_STAGES=1 says another' EXPOUND_MODE=lean MLCHECK_RL_STAGES=1 "$SOLVER" all.list
  no 'MLCHECK_RL_STRICT=1 says another' EXPOUND_MODE=no-universes MLCHECK_RL_STRICT=1 "$SOLVER" all.list; no 'MLCHECK_RL_STRICT without MLCHECK_RL_STAGES' MLCHECK_RL_STRICT=1 "$SOLVER" all.list
  no 'MLCHECK_RL_NOINDRULE' EXPOUND_MODE=no-universes MLCHECK_RL_NOINDRULE=1 "$SOLVER" all.list
  EXPOUND_MODE=no-universes MLCHECK_RL_STAGES=1 MLCHECK_OUT=s.tsv "$SOLVER" all.list > s.log || fail "the solver" s.log
  EXPOUND_MODE=zfc MLCHECK_RL_STAGES=1 MLCHECK_RL_STRICT=1 MLCHECK_OUT=s.tsv "$SOLVER" all.list > s.log || fail "the solver" s.log
fi
echo "contradictions: refused"

# a derivation extended, as run.sh does it
for f in binary text; do
  export EXPOUND_DERIVATION_FORMAT=$f; rm -f x x.part
  EXPOUND_MODE=no-universes EXPOUND_DERIVATION=x "$exe" a.list > x.log || fail "the base" x.log
  no 'and this run (m "lean-universes" 1)' EXPOUND_MODE=lean EXPOUND_DERIVATION_BASE=x EXPOUND_DERIVATION=x.part "$exe" ab.list
  no 'and this run (m "size-bounds" 1)' EXPOUND_MODE=zfc EXPOUND_DERIVATION_BASE=x EXPOUND_DERIVATION=x.part "$exe" ab.list
  EXPOUND_MODE=no-universes EXPOUND_DERIVATION_BASE=x EXPOUND_DERIVATION=x.part "$exe" ab.list > x.log || fail "extending" x.log
  grep -q '(m "' x.part && fail "the part has an entry"; cat x.part >> x
  if [ $f = binary ]; then first "$S" x; "$exe" --text x > xt.txt || fail "extended" xt.txt; else cp x xt.txt; fi
  [ "$(grep -c '^(d ' xt.txt)" = 6 ] || fail "extended: $f" xt.txt
  [ "$(grep -c '^(m ' xt.txt)" = 1 ] || fail "extended: entries" xt.txt
  "$py" - x old $f <<'P'
import sys
b = open(sys.argv[1], 'rb').read()   # as from before there was an entry
open(sys.argv[2], 'wb').write(b[:6] + b[8 + b[7]:] if sys.argv[3] == 'binary' else b[b.index(b'\n') + 1:])
P
  no 'has no rule for the levels' EXPOUND_MODE=no-universes EXPOUND_DERIVATION_BASE=old EXPOUND_DERIVATION=x.part "$exe" ab.list
done; unset EXPOUND_DERIVATION_FORMAT
echo "a derivation extended: one entry; another rule, or none: refused"

# blocks: made by --post and by a run; taken apart and joined again; a file from before the entry stays without one
post() { mkdir -p $1; ls $2/*.deriv > $1.l; "$exe" --post $1 $1.l $3 $4 > $1.log 2>&1 || fail "--post $1" $1.log; }
for m in lean nou zfc; do
  e=$L; [ $m = nou ] && e=$S; [ $m = zfc ] && e=$Z
  post p.$m $m -blocks; first "$e" p.$m/*.deriv; "$exe" --text p.$m/A.deriv | grep -q '^(so "b")' || fail "no block"
  post p2.$m p.$m; post p3.$m p.$m -unused; for f in A B E; do cmp p.$m/$f.deriv p2.$m/$f.deriv && cmp p.$m/$f.deriv p3.$m/$f.deriv || fail "--post of blocks"; done
done
run sc EXPOUND_MODE=lean EXPOUND_SCOPED=3 EXPOUND_THREADS=2; first "$L" sc/*.deriv
mkdir old.d; "$py" - lean/*.deriv <<'P'
import os, sys
for f in sys.argv[1:]: b = open(f, 'rb').read(); open('old.d/' + os.path.basename(f), 'wb').write(b[:6] + b[8 + b[7]:])
P
post p.old old.d -blocks; grep -q '(m "' p.old/*.deriv && fail "--post adds an entry"
echo "blocks: the entry first, once; without one before, without one after"

# what must be refused
"$py" - nou/A.deriv p.nou/A.deriv <<'P'
import os, re, sys
def rec(s): return b'\x02' + bytes([len(s)]) + s
def w(k, n, b): os.makedirs('w', exist_ok=True); open('w/%s%s.deriv' % (n, k), 'wb').write(b)
good = b'(m "limit-stages" 1)'
def moved(b, n):   # the places in the table of blocks, n bytes on
    m = re.search(rb'\(sy (\d{20}) \d+\)$', b)
    if not m: return b
    p = int(m[1]) + n; out = b[:p]
    while p < len(b):
        t = b[p + 2:p + 2 + b[p + 1]]; p += 2 + len(t)
        t = re.sub(rb'^\(s (\d+) (\d+)', lambda x: b'(s %d %d' % (int(x[1]) + n, int(x[2]) + n), t)
        out += rec(re.sub(rb'^\(sy \d+', b'(sy %020d' % (int(m[1]) + n), t))
    return out
for k, f in enumerate(sys.argv[1:]):
    b = open(f, 'rb').read(); r = rec(good); n = 6 + len(r); assert b[6:n] == r
    def put(k, name, e): w(k, name, moved(b[:6] + rec(e) + b[n:], len(e) - len(good)))
    w(k, 'twice', moved(b[:n] + r + b[n:], len(r))); put(k, 'version', b'(m "limit-stages" 2)'); put(k, 'name', b'(m "limit-stagez" 1)')
    put(k, 'shape', b'(m "limit-stages" x)')
    put(k, 'zero', b'(m "limit-stages" 01)')
    i = n + 2 + b[n + 1] if b[n] == 2 else n + 3 + b[n + 2]     # after the next record: a level's, or a rule's code
    w(k, 'late', b[:6] + b[n:i] + r + b[i:])   # the same length
w(0, 'joined', open(sys.argv[1], 'rb').read() * 2)
P
for f in w/*.deriv; do
  echo $f > f.l; rm -rf wp; mkdir wp; "$exe" --post wp f.l -unused > no.log 2>&1 && fail "--post takes $f" no.log
  grep -q "not a rule and version\|only a derivation's first record" no.log || fail "--post $f: another reason" no.log
done
ls w/*.deriv > w.l; "$scan" w w.l 2> /dev/null || fail "scan"
for f in twice0 twice1 late0 late1 shape0 shape1 zero0 zero1 joined0; do grep -q "^$f	the rule for the levels: " w.mod.tsv || fail "scan takes $f" w.mod.tsv; done
for f in version0:2 version1:2 name0:1; do grep "^${f%:*}	" w.mod.tsv | cut -f13 | grep -q "^limit-stage[sz] ${f#*:}$" || fail "scan: $f" w.mod.tsv; done
echo "wrong, second and late entries: refused"
for d in lean nou old.d; do ls $d/*.deriv > $d.l; "$scan" $d.s $d.l && CONSTS=1 "$scan" $d.s $d.l || fail "scan $d"; done
[ "$(tail -n +2 nou.s.mod.tsv | cut -f13 | sort -u)" = "limit-stages 1" ] && [ "$(tail -n +2 old.d.s.mod.tsv | cut -f13 | sort -u)" = - ] || fail "scan: the rule's column" nou.s.mod.tsv
if [ -n "$SEMANTIC" ]; then
  set_() { rm -rf set; mkdir set; cp $1/A.deriv $2/B.deriv $3/E.deriv set; ls set/*.deriv > set.l; "$scan" set.s set.l && CONSTS=1 "$scan" set.s set.l || fail "scan of a set"; }
  sem() { "$py" "$SEMANTIC/sem_derivs.py" --derivs set --list all.list --scan set.s "$@" > sem.log 2>&1; }
  nosem() { local t=$1; shift; sem "$@" && fail "sem_derivs.py takes it: $t" sem.log; grep -q -- "$t" sem.log || fail "sem_derivs.py: another reason than $t" sem.log; }
  set_ nou nou nou; sem --check || fail "sem_derivs.py" sem.log; grep -q 'limit-stages 1' sem.log || fail "sem_derivs.py: the rule is not said" sem.log
  sem --out o --name N || fail "sem_derivs.py" sem.log; grep -rq assume o && fail "a rule assumed though the files say theirs"
  set_ nou lean nou; nosem 'B: .*lean-universes 1' --check; set_ nou nou lean; nosem 'E: .*lean-universes 1' --check   # E declares nothing
  set_ nou old.d nou; nosem 'B: .*no rule' --check; nosem 'B: .*no rule' --check --assume-rule 'limit-stages 1'
  set_ old.d old.d old.d; nosem 'assume-rule' --check; sem --out o2 --name N --assume-rule 'limit-stages 1' || fail "--assume-rule" sem.log
  grep -q 'sem_assume_rule = "limit-stages 1"' o2/p1/N_1.thy || fail "the assumed rule is not in the theory" o2/p1/N_1.thy
  set_ lean lean lean; nosem 'assume-rule' --check --assume-rule 'limit-stages 1'
  echo "sem_derivs.py: one rule for a set"
fi
echo ok
