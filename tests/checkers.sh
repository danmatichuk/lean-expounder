#!/bin/bash
# checkers.sh [expounder program]: what the checkers' own code asks of a set (tools/checker_names.py, --checkers of derivs.py and derivs_check.py), with small sources in the form of theirs.
# SEMANTIC=<the folder Semantic of Leanabelle>: those are read too.
here="$(cd "$(dirname "$0")" && (pwd -W 2>/dev/null || pwd))"; exe=${1:-${EXPOUNDER:-$here/../expounder.exe}}; scan=${SCAN:-$here/../scan.exe}; py=python; "$py" -c "" 2>/dev/null || py=python3
exe="$(cd "$(dirname "$exe")" && (pwd -W 2>/dev/null || pwd))/$(basename "$exe")"; tmp="$(mktemp -d)"; trap 'rm -rf "$tmp"' EXIT; cd "$tmp" || exit 1; unset ${!EXPOUND_@}
fail() { echo "FAILED: $1"; [ -z "$2" ] || cat "$2"; exit 1; }
mkdir -p S/Code
cat > S/sem_module.ML <<'P'
(* a comment with "No.name" (* and one in it *) *)
val hand =
  [("Num", ([], "simp add: lim_val")),
   ("Use", (["Num_V_def"], "(rule use_step, assumption) | \
      \(rule use (2))")),
   ("Num._stage", (["Num_V_def"], "rule num_stage; (auto; fail)"))]
val unmodelled = ["sorryAx"]
P
cat > S/Code/sc_module.ML <<'P'
val rule_specs : rule_spec list =
  let val nat = ["Nat", "Nat.rec"] in
    [{rcs = "Nat.rec", ctor = "Nat.zero", np = 0, thm = @{thm a}, consts = nat},
     {rcs = "Eq.rec", ctor = "", np = 2, thm = @{thm b}, consts = ["Eq", "Eq.rec"]}]
  end
val zrule_specs : zrule_spec list =
  let val ws = ["WType"] in
    [{rcs = "WType.rec", ctor = "WType.mk", nargs = 4, thm = @{thm c}, consts = ws}]
  end
val prim_names =
  ["Nat", "Quot"]
fun prim_deps "PEmpty.rec" = ["PEmpty"]
  | prim_deps _ = []
    val has_nat = forall (Symtab.defined present) ["Nat", "Nat.succ"]
P
cat > S/sem_cert.ML <<'P'
val natops =
  [("Nat.add", (@{thm natop_add}, ["add_zero"], [], [])),
   ("Nat.mul", (@{thm natop_mul}, ["mul_zero"], ["Nat.add"], []))]
fun nat_defs_c ctxt = ctxt
P
cat > S/sem_card.ML <<'P'
val last = "T.last"
val needs = ["Num", "T.extra", last]
fun step thy = thy |> add_growing ("Num", (1, th)) |> store_thm (\<^binding>\<open>num_stage\<close>, th)
P
N() { "$py" -I "$here/../tools/checker_names.py" "$@"; }
N S > n.txt 2>&1 || fail "the tables" n.txt
for l in 'Use: after Num' 'Nat.rec: after Nat.zero, Nat' 'PEmpty.rec: after PEmpty' 'WType.rec: after WType.mk, WType' 'numerals with Nat.mul: ImplAux.NatOp.mul_zero, Nat.add, ImplAux.NatOp.add_zero' 'numerals: Nat, Nat.succ' \
  'after the module of T.last, which are there by then: Num, T.extra, T.last; then Num grows, and these can be used: Num._stage'; do grep -qxF "$l" n.txt || fail "not read: $l" n.txt; done
grep -q 'No.name' n.txt && fail "a comment was read" n.txt
bad() { rm -rf Z; cp -r S Z; sed -i "$2" Z/$1; cmp -s S/$1 Z/$1 && fail "test: $2"; N Z > n.txt 2>&1 && fail "sources that have changed: $2"; grep -q 'checker_names.py' n.txt || [ -n "$3" ] && grep -q "$3" n.txt || fail "not said: $2" n.txt; }
bad sem_module.ML 's/^val hand/val byhand/' 'has to follow'; bad sem_card.ML 's/val needs/val wants/' 'has to follow'; bad sem_module.ML 's/("Use", (\[/("Use", (more @ [/' 'entries of hand read'; bad sem_cert.ML 's/@{thm natop_add}, /@{thm natop_add}, x, /' 'natops'
[ -z "$SEMANTIC" ] || N "$SEMANTIC" > n.txt || fail "the checkers' sources" n.txt
echo "the checkers' tables: read; tables of another form refused"
D() { local o=$1; shift; "$py" -I "$here/../tools/derivs.py" --exe "$exe" --scan "$scan" --bounds "$here/../bounds.exe" --mode zfc --list $o.l --same same.txt --out $o --parts 1 --jobs 1 --heap 500 --stop 400 "$@" > $o.txt 2>&1; }
M() { local f=$1; shift; { echo '((L 0 zero)'; echo '(E 0 sort 0) (E 1 pi 0 0) (E 2 bvar 0) (E 3 lam 0 2) (E 4 const "Base" ())'; [ $f != x$o/M1 ] || printf '(def "Base" () 1 3 abbrev)\n(def "Based" () 1 4 abbrev)\n'; for c; do echo "(def \"$c\" () 1 3 abbrev)"; done; echo ')'; } > $f.sexp; }
set_() { local o=$1; shift; mkdir -p x$o; : > $o.l; local k=0 m; for m; do k=$((k+1)); M x$o/M$k $m; echo x$o/M$k.sexp >> $o.l; done; }   # a word for each module, its declarations
: > same.txt
no() { local o=$1 say=$2; shift 2; set_ $o "$@"; D $o --checkers S && fail "$o: not refused" $o.txt; grep -qF "$say" $o.txt && grep -q '^not complete' $o.txt || fail "$o: not said: $say" $o.txt; echo "refused: $say"; }
set_ good "Num Use T.extra T.last" "Num._stage"; D good --checkers S || fail "a good set" good.txt; grep -q 'own code uses' good.txt && fail "said although looked at" good.txt
D good && grep -q '^not looked at: whether the checkers' good.txt || fail "without --checkers: not said" good.txt
no gone 'M1: Use needs Num, which the set does not have' "Use"
no late 'M1: Use needs Num before it, which comes after it, in M1' "Use Num"
no lack 'M1: after the module with T.last the checkers need T.extra, which the set does not have' "Num T.last" "Num._stage"
no after 'M1: after the module with T.last the checkers need T.extra, which comes later, in M2' "Num T.last" "T.extra"
no same 'M1: Num._stage needs what the checkers prove after the module with T.last, and that is M1' "Num T.extra T.last Num._stage"
no none 'M1: Num._stage needs what the checkers prove from T.last, which the set does not have' "Num T.extra Num._stage"
echo 'val x = "T.new"' >> S/sem_cert.ML; no new "the checkers' sources name T.new (sem_cert.ML:5) in a place that" "Num T.extra T.last"
"$py" -I "$here/../tools/derivs_check.py" --scan "$scan" --exe "$exe" --mode zfc --derivs same/derivs --list same/list --tables k --jobs 1 --checkers S > k.txt 2>&1 && fail "derivs_check.py: not refused" k.txt
grep -q 'M1: Num._stage needs what the checkers prove after' k.txt || fail "derivs_check.py: not named" k.txt
echo ok
