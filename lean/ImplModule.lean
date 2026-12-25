/-
Generates the implementations (`Impl.*`, `ImplAux.*`, Leanabelle's `ImplGen.lean`) that a proof needs, into a module that
is compiled, so that Lean's exporter finds them in it as it finds any other constant:

  import <the module of the proof>
  import ImplModule
  #implementations "roots.txt" "GenImpl.also"

They are generated as `#port_modules` and `#port_cone_modules` do: for the modules of Init, then for what the roots depend on
in every other module, in the order of the imports. The second file lists what has to be exported with a constant although
nothing in Lean refers to it, a line for each constant, tabs between the names: the constant, its implementation, the
equations of an implemented recursor, the equations of an operation on numbers. `ExportProof.lean` reads both files.

It needs Leanabelle's `lean/` (compiled) in LEAN_PATH.
-/
import ConeModules
open Lean Meta Elab Command

namespace ImplModule

/-- The roots of a file: a constant's name a line, or `module <name>` for the theorems of a module, internal ones left out;
    `#` starts a comment. `ExportProof.lean` reads the file in the same way. -/
def readRoots (env : Environment) (file : System.FilePath) : IO (List Name) := do
  let mut rs : Array Name := #[]
  for l in ← IO.FS.lines file do
    let l := ((l.splitOn "#").head!).trimAscii.toString
    if l.isEmpty then continue
    if l.startsWith "module " then
      let m := Modules.nameOfString (l.drop 7).toString
      let some i := env.getModuleIdx? m | throw <| IO.userError s!"no module {m}"
      for (n, ci) in env.constants.map₁.toList do
        if env.getModuleIdxFor? n == some i && !n.isInternal then
          if let .thmInfo _ := ci then rs := rs.push n
    else
      let n := Modules.nameOfString l
      unless env.contains n do throw <| IO.userError s!"no constant {n}"
      rs := rs.push n
  return rs.toList

/-- The constant that an equation `ImplAux.Iota.<c>` is about: the longest prefix of `<c>` that is one (a constructor, or a
    recursor before the name of a constructor). -/
partial def ofIota (env : Environment) (n : Name) : Option Name :=
  if n.isAnonymous then none else if env.contains n then some n else ofIota env n.getPrefix

end ImplModule

syntax "#implementations " str str : command

elab_rules : command
  | `(#implementations $rf:str $out:str) => do
    let env0 ← getEnv
    let roots ← ImplModule.readRoots env0 rf.getString
    for m in Modules.chain env0 do
      liftTermElabM <| Modules.generate (Modules.moduleConsts env0 m)
    let cone := Modules.fullCone env0 roots
    let mut byMod : Std.HashMap Nat (Array Name) := {}
    for n in cone do
      let some i := env0.getModuleIdxFor? n | continue
      let some ci := env0.find? n | continue
      unless ci.isUnsafe || ci.isPartial || env0.header.moduleNames[i.toNat]!.getRoot == `Init do
        byMod := byMod.insert i.toNat ((byMod.getD i.toNat #[]).push n)
    for i in [0:env0.header.moduleNames.size] do
      if let some ns := byMod.get? i then
        liftTermElabM <| Modules.generate (ns.qsort (fun a b => a.toString < b.toString))
    let env ← getEnv
    let mut also : Std.HashMap Name (Array Name) := {}
    let impls := env.constants.fold (init := #[]) fun acc n _ => if Modules.isImplName n then acc.push n else acc
    for n in impls.qsort (fun a b => a.toString < b.toString) do
      let c? := if (`ImplAux.Iota).isPrefixOf n then ImplModule.ofIota env (n.replacePrefix `ImplAux.Iota .anonymous)
        else if (`Impl).isPrefixOf n then
          let c := n.replacePrefix `Impl .anonymous
          if env.contains c then some c else none
        else none
      if let some c := c? then also := also.insert c ((also.getD c #[]).push n)
    for (c, es) in natOpEqs do also := also.insert c (also.getD c #[] ++ es.toArray)
    let ls := also.toArray.map fun (c, ns) => "\t".intercalate ((#[c] ++ ns).toList.map (·.toString (escape := false)))
    IO.FS.writeFile out.getString ("\n".intercalate (ls.qsort (· < ·)).toList ++ "\n")
    IO.println s!"{cone.size} constants needed by {roots.length} roots; {impls.size} constants of implementations, {also.size} constants with some"
