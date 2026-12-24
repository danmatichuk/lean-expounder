/-
Lean's kernel on the declarations expounder checks, timed per module and per declaration, for the
comparison of ANALYSIS_PLAN.md (step 1).

The environment is the one the `mod8` export was taken from (the imports below, as
export/ConeMods8.lean has them). Its constants are replayed into an empty kernel environment
module by module, in the order expounder checked them: the core modules (`core_order.txt`, files in
CIC/export/mod), then the modules of `mod8/modules.txt`. A module's constants are the names its
export file declares (def, thm, opaque, axiom, ind, ctor, rec, quot); names with no Lean constant
(`Impl.*`, `ImplAux.*`, which the export adds) are counted and left out.

The replay is a copy of `Lean.Replay` (Lean 4.35) that times each `addDeclCore` (the kernel check
of one declaration, or of one mutual block of inductive types with its constructors and
recursors) and keeps going after a constant the kernel rejects (logged, and what depends on it
then fails too).

Output (TSV, OUT below):
  M  module  names  added  missing  failed  seconds(kernel)  seconds(wall)
  D  module  name  ms          every declaration that took at least THRESH_MS, and the names of
                               WATCH (expounder's timeouts) whatever their time
  E  module  name  message     a declaration the kernel did not take

Run (Git Bash), one process, one thread of kernel work:
  cd CODE/grh-lean/grh-compact && CIC_DIR=<this repository> lake env sh -c 'LEAN_PATH="$LEAN_PATH;CODE\grh-lean\cic-tools3;CODE\grh-lean\reproofs_olean" lean --tstack=400000 $CIC_DIR/expounder/lean/KReplay.lean'
-/
import Main
import BandLimitsSplit
import ComplexShellsSplit
import FixedLinesSplit
import KernelReductionSplit
import LiftCharactersSplit
import NormalizationPullbackSplit
import TestEnvelopeSplit
import TestCoverSplit
import CrystallineCongruenceSplit
import GaloisRepSplit
import CrystallineFrobRelSplit
import GRHBridge
import GRHPort
import Lean.Replay
open Lean

namespace KReplay

-- core modules and their order, under this repository (CIC_DIR, "." if unset)
def CORE_DIR : String := "export/mod"
def CORE_ORDER : String := "tools/core_order.txt"
def MOD8_DIR : String := "CODE/grh-lean/export/mod8"
def RESULTS_DIR : String := "CODE/mlcheck_states/results"
def OUT : String := "CODE/mlcheck_states/lean_replay/replay.tsv"
def THRESH_MS : Nat := 100

structure State where
  env : Kernel.Environment
  remaining : NameSet := {}
  pending : NameSet := {}
  postponedConstructors : NameSet := {}
  postponedRecursors : NameSet := {}
  /-- kernel time of each declaration added, in nanoseconds -/
  times : Array (Name × Nat) := #[]
  errors : Array (Name × String) := #[]

abbrev M := ReaderT (Std.HashMap Name ConstantInfo) <| StateRefT State IO

def isTodo (name : Name) : M Bool := do
  if (← get).remaining.contains name then
    modify fun s => { s with remaining := s.remaining.erase name, pending := s.pending.insert name }
    return true
  return false

def addDecl (name : Name) (d : Declaration) : M Unit := do
  let t0 ← IO.monoNanosNow
  let r := (← get).env.addDeclCore 0 0 d (cancelTk? := none)
  let t1 ← IO.monoNanosNow
  match r with
  | .ok env => modify fun s => { s with env := env, times := s.times.push (name, t1 - t0) }
  | .error ex =>
    let msg ← (ex.toMessageData {}).toString
    modify fun s => { s with errors := s.errors.push (name, msg.replace "\n" " ") }

mutual
partial def replayConstant (name : Name) : M Unit := do
  if ← isTodo name then
    let some ci := (← read)[name]? | return
    replayConstants ci.getUsedConstantsAsSet
    if (← get).pending.contains name then
      match ci with
      | .defnInfo info => addDecl name (.defnDecl info)
      | .thmInfo info => addDecl name (.thmDecl info)
      | .axiomInfo info => addDecl name (.axiomDecl info)
      | .opaqueInfo info => addDecl name (.opaqueDecl info)
      | .inductInfo info =>
        let tbl ← read
        let all : List ConstantInfo := info.all.filterMap fun n => tbl.get? n
        for o in all do
          modify fun s => { s with remaining := s.remaining.erase o.name, pending := s.pending.erase o.name }
        let ctorInfo := all.map fun ci =>
          (ci, ci.inductiveVal!.ctors.filterMap fun n => tbl.get? n)
        for (_, ctors) in ctorInfo do
          for ctor in ctors do
            replayConstants ctor.getUsedConstantsAsSet
        let types : List InductiveType := ctorInfo.map fun ⟨ci, ctors⟩ =>
          { name := ci.name, type := ci.type,
            ctors := ctors.map fun ci => { name := ci.name, type := ci.type } }
        addDecl name (.inductDecl info.levelParams info.numParams types false)
      | .ctorInfo info =>
        modify fun s => { s with postponedConstructors := s.postponedConstructors.insert info.name }
      | .recInfo info =>
        modify fun s => { s with postponedRecursors := s.postponedRecursors.insert info.name }
      | .quotInfo _ =>
        replayConstant `Eq
        addDecl name .quotDecl
      modify fun s => { s with pending := s.pending.erase name }

partial def replayConstants (names : NameSet) : M Unit := do
  for n in names do replayConstant n
end

/-- The constructors and recursors the kernel generated must be the ones of the environment. -/
def checkPostponed : M Unit := do
  for c in (← get).postponedConstructors do
    match (← get).env.find? c, (← read)[c]? with
    | some (.ctorInfo i), some (.ctorInfo i') =>
      unless i == i' do modify fun s => { s with errors := s.errors.push (c, "constructor differs") }
    | _, _ => modify fun s => { s with errors := s.errors.push (c, "no such constructor") }
  for r in (← get).postponedRecursors do
    match (← get).env.find? r, (← read)[r]? with
    | some (.recInfo i), some (.recInfo i') =>
      unless i == i' do modify fun s => { s with errors := s.errors.push (r, "recursor differs") }
    | _, _ => modify fun s => { s with errors := s.errors.push (r, "no such recursor") }
  modify fun s => { s with postponedConstructors := {}, postponedRecursors := {} }

/-- The name a declaration line of an export file declares, as the export wrote it. -/
def declName? (line : String) : Option String := Id.run do
  let kws := ["(def ", "(thm ", "(opaque ", "(axiom ", "(ind ", "(ctor ", "(rec ", "(quot "]
  let some kw := kws.find? (line.startsWith ·) | return none
  let rest := line.drop kw.length
  if rest.startsWith "\"" then
    let body := rest.drop 1
    return some (body.takeWhile (· != '"')).toString
  else if rest.startsWith "(u " then
    let nums := (rest.drop 3).takeWhile (· != ')') |>.toString.splitOn " "
    let bytes := nums.filterMap (·.toNat?) |>.map (·.toUInt8)
    return String.fromUTF8? (ByteArray.mk bytes.toArray)
  else return none

/-- Add `n` and, before it, what it uses, without the kernel's check (for the dependencies of a
    module replayed on its own, which are not what is timed): definitions, theorems, opaques and
    axioms one by one, inductive types as one block with their constructors and recursors. -/
partial def addUnchecked (env : Environment) (deps : NameSet) (n : Name)
    (st : Kernel.Environment × NameSet) : Kernel.Environment × NameSet := Id.run do
  let (kenv, done) := st
  if done.contains n || !deps.contains n then return st
  let some ci := env.find? n | return st
  let mut done := done.insert n
  let mut kenv := kenv
  let used := match ci with
    | .inductInfo v => v.all.foldl (fun s m => match env.find? m with
        | some c => s ++ c.getUsedConstantsAsSet ++
            (match c with | .inductInfo w => w.ctors.foldl (fun s2 k => match env.find? k with
                | some kc => s2 ++ kc.getUsedConstantsAsSet | none => s2) {} | _ => {})
        | none => s) {}
    | .ctorInfo v => NameSet.empty.insert v.induct
    | .recInfo v => v.all.foldl (fun s m => s.insert m) {}
    | _ => ci.getUsedConstantsAsSet
  for u in used do
    (kenv, done) := addUnchecked env deps u (kenv, done)
  let decl? : Option Declaration := match ci with
    | .defnInfo v => some (.defnDecl v)
    | .thmInfo v => some (.thmDecl v)
    | .opaqueInfo v => some (.opaqueDecl v)
    | .axiomInfo v => some (.axiomDecl v)
    | .inductInfo v =>
        if (kenv.find? n).isSome then none else
        let ctorOf (k : Name) : Option Constructor :=
          (env.find? k).map (fun kc => ({ name := k, type := kc.type } : Constructor))
        let typeOf (m : Name) : Option InductiveType :=
          match env.find? m with
          | some (.inductInfo w) =>
            some ({ name := m, type := w.type, ctors := w.ctors.filterMap ctorOf } : InductiveType)
          | _ => none
        let types := v.all.filterMap typeOf
        some (.inductDecl v.levelParams v.numParams types v.isUnsafe)
    | _ => none
  if let some d := decl? then
    match kenv.addDeclWithoutChecking d with
    | .ok e =>
      kenv := e
      if let .inductInfo v := ci then
        for m in v.all do done := done.insert m
    | .error _ => pure ()
  return (kenv, done)

/-- What the constants `ns` need, outside `ns`: everything their terms use, transitively, with
    the constructors and recursors of the inductive types among them. -/
def depClosure (env : Environment) (ns : NameSet) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo : Array Name := ns.foldl (init := #[]) fun a n =>
    match env.find? n with
    | some ci => a ++ ci.getUsedConstantsAsSet.toArray
    | none => a
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n || ns.contains n then continue
    seen := seen.insert n
    if let some ci := env.find? n then
      todo := todo ++ ci.getUsedConstantsAsSet.toArray
      match ci with
      | .inductInfo v => todo := todo ++ v.all.toArray ++ v.ctors.toArray
      | .ctorInfo v => todo := todo.push v.induct
      | .recInfo v => todo := todo ++ v.all.toArray
      | _ => pure ()
  return seen

end KReplay

open KReplay in
set_option maxRecDepth 100000 in
run_cmd do
  let some sel := (← IO.getEnv "KREPLAY_MODULES") | return
  let env ← getEnv
  let byStr : Std.HashMap String Name :=
    env.constants.fold (init := {}) fun m n _ => m.insert (n.toString (escape := false)) n
  let out := (← IO.getEnv "KREPLAY_OUT").getD OUT
  IO.FS.createDirAll (System.FilePath.mk out).parent.get!
  let h ← IO.FS.Handle.mk out .write
  for m in sel.splitOn "," do
    let lines ← IO.FS.lines (MOD8_DIR ++ "/" ++ m ++ ".sexp")
    let mut newC : Std.HashMap Name ConstantInfo := {}
    let mut names := 0
    let mut missing := 0
    for l in lines do
      if let some s := declName? l then
        names := names + 1
        match byStr[s]? with
        | some nm =>
          if let some ci := env.find? nm then
            if !ci.isUnsafe && !ci.isPartial then newC := newC.insert nm ci
        | none => missing := missing + 1
    let own := newC.fold (init := ({} : NameSet)) fun s nm _ => s.insert nm
    -- the dependencies, unchecked; Quot by its declaration (the kernel's flag for it)
    let d0 ← IO.monoNanosNow
    let deps := depClosure env own
    let mut kenv := (← liftM mkEmptyEnvironment : Environment).toKernelEnv
    let quotNames := [`Quot, `Quot.mk, `Quot.lift, `Quot.ind]
    let mut done : NameSet := quotNames.foldl (·.insert ·) {}
    if deps.contains `Quot then
      for n in [`Eq] do (kenv, done) := addUnchecked env deps n (kenv, done)
      match kenv.addDeclCore 0 0 .quotDecl (cancelTk? := none) with
      | .ok e => kenv := e
      | .error _ => IO.println "Quot not added"
    for n in deps do
      (kenv, done) := addUnchecked env deps n (kenv, done)
    let d1 ← IO.monoNanosNow
    let w0 ← IO.monoNanosNow
    let (_, st) ← (do
        for nm in own do replayConstant nm
        checkPostponed : M Unit).run newC |>.run { env := kenv, remaining := own }
    let w1 ← IO.monoNanosNow
    let kernelNs := st.times.foldl (fun a (_, t) => a + t) 0
    h.putStrLn s!"M\t{m}\t{names}\t{st.times.size}\t{missing}\t{st.errors.size}\t{kernelNs.toFloat / 1e9}\t{(w1 - w0).toFloat / 1e9}\tdeps {deps.size} in {(d1 - d0).toFloat / 1e9}"
    for (nm, t) in st.times do
      h.putStrLn s!"D\t{m}\t{nm.toString (escape := false)}\t{t.toFloat / 1e6}"
    for (nm, e) in st.errors do
      h.putStrLn s!"E\t{m}\t{nm.toString (escape := false)}\t{e.take 300}"
    h.flush
    IO.println s!"{m}: {st.times.size} added, {st.errors.size} errors, kernel {kernelNs.toFloat / 1e9} s"

open KReplay in
set_option maxRecDepth 100000 in
run_cmd do
  if (← IO.getEnv "KREPLAY_MODULES").isSome then return
  let env ← getEnv
  -- the constants by the name the export writes (Name.toString without escapes)
  let byStr : Std.HashMap String Name :=
    env.constants.fold (init := {}) fun m n _ => m.insert (n.toString (escape := false)) n
  -- expounder's timeouts (T lines of its results), to report whatever Lean's time
  let mut watch : Std.HashSet String := {}
  for e in (← System.FilePath.readDir RESULTS_DIR) do
    if e.path.extension == some "tsv" then
      for l in (← IO.FS.lines e.path) do
        let f := l.splitOn "\t"
        if f.length ≥ 3 && f[0]! == "T" then watch := watch.insert f[2]!
  let cic := (← IO.getEnv "CIC_DIR").getD "."
  let core ← IO.FS.lines (cic ++ "/" ++ CORE_ORDER)
  let mods ← IO.FS.lines (MOD8_DIR ++ "/modules.txt")
  let files : Array (String × String) :=
    (core.filter (· ≠ "")).map (fun m => (m, cic ++ "/" ++ CORE_DIR ++ "/" ++ m ++ ".sexp")) ++
    (mods.filter (· ≠ "")).map (fun m => (m, MOD8_DIR ++ "/" ++ m ++ ".sexp"))
  let out := (← IO.getEnv "KREPLAY_OUT").getD OUT
  let maxN := ((← IO.getEnv "KREPLAY_MAX").bind String.toNat?).getD files.size
  let files := files.extract 0 maxN
  IO.FS.createDirAll (System.FilePath.mk out).parent.get!
  let h ← IO.FS.Handle.mk out .write
  let mut kenv := (← liftM mkEmptyEnvironment : Environment).toKernelEnv
  let tAll0 ← IO.monoNanosNow
  let mut n := 0
  for (m, path) in files do
    n := n + 1
    let lines ← IO.FS.lines path
    let mut newC : Std.HashMap Name ConstantInfo := {}
    let mut names := 0
    let mut missing := 0
    for l in lines do
      if let some s := declName? l then
        names := names + 1
        match byStr[s]? with
        | some nm =>
          if let some ci := env.find? nm then
            if !ci.isUnsafe && !ci.isPartial && (kenv.find? nm).isNone then newC := newC.insert nm ci
        | none => missing := missing + 1
    let remaining := newC.fold (init := ({} : NameSet)) fun s nm _ => s.insert nm
    let w0 ← IO.monoNanosNow
    let (_, st) ← (do
        for nm in remaining do replayConstant nm
        checkPostponed : M Unit).run newC |>.run { env := kenv, remaining }
    let w1 ← IO.monoNanosNow
    kenv := st.env
    let kernelNs := st.times.foldl (fun a (_, t) => a + t) 0
    h.putStrLn s!"M\t{m}\t{names}\t{st.times.size}\t{missing}\t{st.errors.size}\t{kernelNs.toFloat / 1e9}\t{(w1 - w0).toFloat / 1e9}"
    for (nm, t) in st.times do
      let s := nm.toString (escape := false)
      if t ≥ THRESH_MS * 1000000 || watch.contains s then
        h.putStrLn s!"D\t{m}\t{s}\t{t.toFloat / 1e6}"
    for (nm, e) in st.errors do
      h.putStrLn s!"E\t{m}\t{nm.toString (escape := false)}\t{e.take 300}"
    h.flush
    if n % 200 == 0 then
      IO.println s!"{n} of {files.size} modules, {((← IO.monoNanosNow) - tAll0).toFloat / 1e9} s"
  IO.println s!"done: {files.size} modules, {((← IO.monoNanosNow) - tAll0).toFloat / 1e9} s"
