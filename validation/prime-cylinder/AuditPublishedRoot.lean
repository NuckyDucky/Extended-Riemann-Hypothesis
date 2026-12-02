import Lean.Environment
import Lean.Util.FoldConsts

/-! Inspect the transitive dependency graph of the same parsed public export
that was accepted by leanchecker. No declaration is installed by this program. -/
open Lean

def main (args : List String) : IO Unit := do
  let [src] := args | throw (IO.userError "Pass the cache prefix written by PrepareDirichletExport.")
  let data ← readModuleDataParts ((Array.range 32).map fun i => ⟨s!"{src}.{i}"⟩)
  let mut archive : Std.HashMap Name ConstantInfo := {}
  for (part, _) in data do
    for ci in part.constants do archive := archive.insert ci.name ci
  let root := `LFunction_eq_zero_re
  let some (.thmInfo top) := archive[root]? | throw (IO.userError "Missing published theorem")
  unless top.type == mkConst `DirichletLZerosOnLine do throw (IO.userError "The statement differs")
  let mut stack := #[root]
  let mut seen : NameSet := {}
  let mut axioms : NameSet := {}
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := archive[n]? | throw (IO.userError s!"Missing dependency {n}")
    if ci.isUnsafe || ci.isPartial then throw (IO.userError s!"Disallowed dependency {n}")
    if let .axiomInfo _ := ci then axioms := axioms.insert n
    stack := stack ++ ci.getUsedConstantsAsSet.toList.toArray
    match ci with
    | .inductInfo v => stack := stack ++ v.all.toArray ++ v.ctors.toArray
    | .ctorInfo v => stack := stack.push v.induct
    | .recInfo v => stack := stack ++ v.all.toArray ++ v.rules.toArray.flatMap (fun r => r.rhs.getUsedConstants)
    | _ => pure ()
  let allowed := [`Classical.choice, `Quot.sound, `propext]
  unless axioms.size == allowed.length && allowed.all axioms.contains do
    throw (IO.userError s!"Unexpected axiom set {axioms.toList}")
  IO.println s!"{root} : DirichletLZerosOnLine"
  IO.println s!"Transitive axiom set: {allowed}"
  IO.println s!"Traversed {seen.size} declarations."
