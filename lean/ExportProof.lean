/-
Writes Lean's own export (NDJSON) of what some theorems need, and the module of each declaration, which the export leaves out.

  exportProof <module> <roots file> <file of what goes with a constant> <out>.ndjson

`<module>` is the module compiled from `#implementations` (`ImplModule.lean`), which imports the proof; the two files are those
it read and wrote. The export has what the roots depend on through types, values, proofs, constructors and recursors, the
projection functions of its structures, and with each constant its implementation and equations. `<out>.modules` has a line
`module <name>` for each module, in the order of the imports, and after it a line for each of its declarations, a space
before the name. A constructor or a recursor goes with its type and has no line.

A declaration is listed under the module that declares it, or under an earlier one that needs it already: the module that
an auxiliary constant is found in can be later than one that uses it. What the implementations declare is listed under the
first module that needs it. So each module refers only to itself and to modules before it.
-/
import LeanExport.Basic
open Lean

def fail {α} (s : String) : IO α := throw <| IO.userError s

/-- Constants by their printed names; `none`: two constants print alike. -/
def nameTable (env : Environment) : Std.HashMap String (Option Name) :=
  env.constants.map₁.fold (init := {}) fun t n _ =>
    let s := n.toString (escape := false)
    t.insert s (if t.contains s then none else some n)

def readRoots (env : Environment) (find : String → IO Name) (file : System.FilePath) : IO (Array Name) := do
  let mut rs : Array Name := #[]
  for l in ← IO.FS.lines file do
    let l := ((l.splitOn "#").head!).trimAscii.toString
    if l.isEmpty then continue
    if l.startsWith "module " then
      let m := (l.drop 7).toString
      let some i := env.header.moduleNames.findIdx? (·.toString (escape := false) == m) | fail s!"no module {m}"
      let ns := env.constants.map₁.fold (init := #[]) fun acc n ci =>
        if (env.getModuleIdxFor? n).any (·.toNat == i) && !n.isInternal && ci matches .thmInfo _ then acc.push n else acc
      rs := rs ++ ns.qsort (fun a b => a.toString < b.toString)
    else rs := rs.push (← find l)
  return rs

/-- What is exported when `n` is, the members of its group (types of one declaration with their constructors and
    recursors; the quotient) apart. -/
def needs (env : Environment) (also : Std.HashMap Name (Array Name)) (n : Name) : Array Name := Id.run do
  let some ci := env.find? n | return #[]
  let mut r := ci.type.getUsedConstants ++ also.getD n #[]
  -- numbers and strings: the exporter writes these constants with a literal
  let lits (e : Expr) (r : Array Name) : Array Name := Id.run do
    let mut r := r
    if (e.find? (· matches .lit (.natVal _))).isSome then r := r.push ``Nat
    if (e.find? (· matches .lit (.strVal _))).isSome then r := r ++ #[``Char.ofNat, ``String.ofList]
    return r
  r := lits ci.type r
  if let some v := ci.value? (allowOpaque := true) then r := lits v (r ++ v.getUsedConstants)
  match ci with
  | .inductInfo v =>
    r := r ++ v.all.toArray ++ v.ctors.toArray ++ (v.all.map mkRecName).toArray
    for i in [0:v.numNested] do r := r.push (v.all.head! ++ Name.mkSimple s!"rec_{i + 1}")
    if let some info := getStructureInfo? env n then r := r ++ info.fieldInfo.map (·.projFn)
  | .ctorInfo v => r := r.push v.induct
  | .recInfo v => r := v.rules.foldl (fun r q => lits q.rhs (r ++ q.rhs.getUsedConstants)) (r ++ v.all.toArray)
  | .quotInfo _ => r := r ++ #[``Quot, ``Quot.mk, ``Quot.lift, ``Quot.ind, ``Eq]
  | _ => pure ()
  return r

def main (args : List String) : IO UInt32 := do
  let [m, rootsFile, alsoFile, out] := args | IO.eprintln "usage: exportProof <module> <roots file> <also file> <out>.ndjson"; return 2
  unless out.endsWith ".ndjson" do fail "the output's name must end in .ndjson"
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := m.toName }] {}
  let tab := nameTable env
  let find (s : String) : IO Name := match tab[s]? with
    | some (some n) => pure n
    | some none => fail s!"two constants print as {s}"
    | none => fail s!"no constant {s}"
  let roots ← readRoots env find rootsFile
  let mut also : Std.HashMap Name (Array Name) := {}
  for l in ← IO.FS.lines alsoFile do
    unless l.isEmpty do
      let c :: ns := l.splitOn "\t" | continue
      also := also.insert (← find c) (← ns.toArray.mapM find)
  let ok (n : Name) : Bool := match env.find? n with
    | some ci => !ci.isUnsafe && !ci.isPartial
    | none => false
  for r in roots do unless ok r do fail s!"{r} is unsafe or partial"
  -- all that is needed, by the module that declares it
  let mut seen : NameHashSet := {}
  let mut todo := roots
  let mut byMod : Array (Array Name) := .replicate env.header.moduleNames.size #[]
  while h : todo.size > 0 do
    let n := todo.back
    todo := todo.pop
    if seen.contains n || !ok n then continue
    seen := seen.insert n
    if let some i := env.getModuleIdxFor? n then byMod := byMod.modify i.toNat (·.push n)
    todo := todo ++ needs env also n
  -- each constant under the first module that needs it. The implementations are not declared by the proof's modules
  let mut listed : NameHashSet := {}
  let mut order : Array Name := #[]
  let mut lines : Array String := #[]
  let mut mods := 0
  for i in [0:byMod.size] do
    let mut here : Array Name := #[]
    let own := byMod[i]!.filter fun n => !(`Impl).isPrefixOf n && !(`ImplAux).isPrefixOf n
    for r in own.qsort (fun a b => a.toString < b.toString) do
      let mut st := #[r]
      while h : st.size > 0 do
        let n := st.back
        st := st.pop
        if listed.contains n || !ok n then continue
        listed := listed.insert n
        here := here.push n
        st := st ++ needs env also n
    let shown := here.filter fun n => match env.find? n with
      | some (.ctorInfo _) | some (.recInfo _) => false
      | _ => true
    if shown.isEmpty then continue
    mods := mods + 1
    lines := lines.push s!"module {env.header.moduleNames[i]!.toString (escape := false)}"
    for n in shown do lines := lines.push s!" {n.toString (escape := false)}"
    order := order ++ here
  unless order.size == seen.size do fail s!"{seen.size} constants needed, {order.size} listed"
  IO.FS.writeFile ((out.dropEnd 7).toString ++ ".modules") ("\n".intercalate lines.toList ++ "\n")
  IO.eprintln s!"{roots.size} roots, {order.size} constants, {mods} modules"
  -- Lean's exporter prints
  let h ← IO.FS.Handle.mk out .write
  let old ← IO.setStdout (IO.FS.Stream.ofHandle h)
  LeanExport.dumpEnv env (some order.toList)
  h.flush
  let _ ← IO.setStdout old
  return 0
