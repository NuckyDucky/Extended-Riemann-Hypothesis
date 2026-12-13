import Lean
import AxisInterfaces

/-!
# Read actual import names and direct edges from the checked environment

All references count toward the kernel closure. A separate edge list
records only references in theorem values. The unused part of the
environment contributes to the import count only. The type comparison
is by definitional equality.
-/

example : ExtendedRiemannHypothesis.Statement =
    (∀ (F : Type) [Field F] [NumberField F],
      ∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧
        (∀ s : ℂ, 1 < s.re → Z s = (s - 1) * NumberField.dedekindZeta F s) ∧
        (∀ s : ℂ, 0 < s.re → Z s = 0 → s.re = 1 / 2)) := rfl

open Lean

private def traceAxis (root : Name) : CoreM Unit := do
  let env ← getEnv
  let kernel := env.checked.get
  let some (.thmInfo _) := kernel.find? root | throwError "missing root {root}"
  let file ← IO.FS.Handle.mk "interfaces-graph.ndjson" .write
  let expected ← collectAxioms root
  file.putStrLn (toJson (expected.map toString)).compress
  file.putStrLn (toJson (env.header.moduleNames.map toString)).compress
  let mut queue := #[root]
  let mut index : Std.HashMap Name Nat := ({} : Std.HashMap Name Nat).insert root 0
  let mut i := 0
  let mut chunk := ""
  while i < queue.size do
    let n := queue[i]!
    let some ci := kernel.find? n | throwError "unresolved {n}"
    let some idx := env.getModuleIdxFor? n | throwError "no module for {n}"
    if ci.isUnsafe || ci.isPartial then throwError "unsafe or partial declaration {n}"
    let kind := match ci with
      | .axiomInfo _ => "axiom"
      | .thmInfo _ => "theorem"
      | _ => ""
    let moduleName := env.header.moduleNames[idx.toNat]!.toString
    let mut edges : Array Nat := #[]
    let mut body : Array Nat := #[]
    let thm := match ci with
      | .thmInfo th => some th.value.getUsedConstantsAsSet
      | _ => none
    for d in ci.getUsedConstantsAsSet do
      unless index.contains d do
        index := index.insert d queue.size
        queue := queue.push d
      let j := index[d]!
      edges := edges.push j
      if thm.any (·.contains d) then body := body.push j
    let row := Json.arr #[toJson n.toString, toJson moduleName, toJson kind, toJson edges, toJson body]
    chunk := chunk ++ row.compress ++ "\n"
    i := i + 1
    if i % 1024 == 0 then
      file.putStr chunk
      chunk := ""
  file.putStr chunk
  file.flush
  IO.println s!"CHECKED_GRAPH {root} {i}"

set_option maxHeartbeats 0 in
#eval traceAxis `FieldTarget.AxisSigned.of_mirror_noCrossing
