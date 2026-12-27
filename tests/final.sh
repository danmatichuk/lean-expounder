#!/bin/bash
# final.sh [expounder program]: the names that Isabelle's final theories use, from the theories (tools/theory_names.py), and a set of derivations that lacks some (--final of derivs.py and derivs_check.py).
here="$(cd "$(dirname "$0")" && (pwd -W 2>/dev/null || pwd))"; exe=${1:-${EXPOUNDER:-$here/../expounder.exe}}; scan=${SCAN:-$here/../scan.exe}; py=python; "$py" -c "" 2>/dev/null || py=python3
exe="$(cd "$(dirname "$exe")" && (pwd -W 2>/dev/null || pwd))/$(basename "$exe")"; tmp="$(mktemp -d)"; trap 'rm -rf "$tmp"' EXIT; cd "$tmp" || exit 1; unset ${!EXPOUND_@}
fail() { echo "FAILED: $1"; [ -z "$2" ] || cat "$2"; exit 1; }
cat > m.modules <<'P'
module A
 Num
 Port.zero
 Port.add
 Port.add_comm
 Main.result
 other
P
cat > F.thy <<'P'
(* Of the comments only what is in cartouches: "other", and \<open>Main.result\<close> *)
theory F imports B begin
local_setup \<open>fn lthy => let
    val [r, z] = map (Sem_Port.membership lthy) ["Num", "Port.zero"];
    fun spec kind c = (kind, "Port" ^ "." ^ c, Binding.name ("L_" ^ c));
    val cs = ["zero",
      "add"]; val ts = ["add_comm"];
  in Sem_Port.port (map (spec Sem_Port.Constant) cs @ [(Sem_Port.Theorem, "Num.succ", \<^binding>\<open>s\<close>)]) lthy end\<close>
lemma "x = y" by (simp add: foo)
end
P
N() { "$py" -I "$here/../tools/theory_names.py" --modules m.modules "$@"; }
N F.thy > names 2> err || fail "the names of a theory" err
[ "$(tr '\n' ' ' < names)" = "Main.result Num Num.succ Port.add Port.add_comm Port.zero " ] || fail "other names" names
sed 's/"add_comm"/"add_comm", "gone"/' F.thy > G.thy; N G.thy > /dev/null 2> err && fail "a name that the export does not have"; grep -q 'G.thy: gone is no declaration of the export' err || fail "not named" err
echo 'theory H imports F begin end' > H.thy; N H.thy > /dev/null 2>&1 && fail "theories without a name"
echo "the names in theories: found, and an unknown one refused"
cat > A.sexp <<'P'
((L 0 zero)
(E 0 sort 0) (E 1 pi 0 0) (E 2 bvar 0) (E 3 lam 0 2) (E 4 const "Num" ())
(def "Num" () 1 3 abbrev)
(def "Main.result" () 1 4 abbrev)
)
P
echo A.sexp > l; : > same.txt; printf 'Num\nMain.result\n' > good; printf 'Num\nPort.zero\nMain.result\nPort.add\n' > more
D() { "$py" -I "$here/../tools/derivs.py" --exe "$exe" --scan "$scan" --bounds "$here/../bounds.exe" --mode zfc --list l --same same.txt --out $1 --parts 1 --jobs 1 --heap 500 --stop 400 "${@:2}" > $1.txt 2>&1; }
D a --final good || fail "all are there" a.txt; tail -1 a.txt | grep -q '^complete' || fail "not said" a.txt
D b && grep -q '^not looked at: whether the final theories' b.txt || fail "without --final: not said" b.txt
D c --final more && fail "two are lacking" c.txt; grep -q 'the final theories need 2 declarations that the set does not have.*: Port.zero, Port.add$' c.txt || fail "not named" c.txt; grep -q '^not complete' c.txt || fail "not said" c.txt
C() { "$py" -I "$here/../tools/derivs_check.py" --scan "$scan" --exe "$exe" --mode zfc --derivs a/derivs --list l --tables k --jobs 1 --final $1 > k.txt 2>&1; }
C good || fail "derivs_check.py" k.txt; C more && fail "derivs_check.py: two are lacking"; grep -q ': Port.zero, Port.add$' k.txt || fail "derivs_check.py: not named" k.txt
echo "a set without them: refused by name"; echo ok
