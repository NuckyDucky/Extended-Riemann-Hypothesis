import Lean
import RecoveryERH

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

/-- Inspect direct references inside proof terms. The ordinary graph
report shows one shortest path per theorem. Here we also check both
branches leading to the same matrix identities. -/
private def checkChain (route : List Name) : CoreM Unit := do
  let kernel := (← getEnv).checked.get
  for src in route, dst in route.drop 1 do
    let some (.thmInfo h) := kernel.find? src | throwError "expected a theorem {src}"
    unless h.value.getUsedConstantsAsSet.contains dst do
      throwError "missing theorem-body edge from {src} to {dst}"

open FieldTarget.Recovery in
private def checkShared (root : Name) : CoreM Unit := do
  let analytic := [root, ``supplied_line, ``line, ``strip, ``lift_layer,
    ``lift_of_exact, ``relative_order, ``quotient_eq]
  let price := [root, ``supplied_line, ``matrix_obstruction, ``FieldTarget.RecoveryPrice.forget]
  let transfer := [root, ``supplied_line, ``control_of_matrix,
    ``FieldTarget.RecoveryPrice.transfer, ``FieldTarget.RecoveryPrice.join]
  let crossing := [``Joint.crossing_eq, ``Joint.compose, ``Joint.pair]
  for side in [[``top_side, ``top_read], [``base_side, ``base_read]] do
    checkChain (analytic ++ side ++ [``Joint.resolve, ``Joint.factor])
  for route in [price, transfer] do
    checkChain (route ++ crossing ++ [``Joint.resolve, ``Joint.factor])
    checkChain (route ++ crossing ++ [``inverse, ``node_injective])
  checkChain [root, ``conclusion, ``reading_zero, ``reading_eq, ``reconstruct, ``reconstruction,
    ``coefficient_eq, ``convergence, ``difference, ``exact_row, ``inverse, ``node_injective]

private def traceAxis (root : Name) : CoreM Unit := do
  checkShared root
  let env ← getEnv
  let kernel := env.checked.get
  let some (.thmInfo _) := kernel.find? root | throwError "missing root {root}"
  let file ← IO.FS.Handle.mk "recovery-graph.ndjson" .write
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
#eval traceAxis `FieldTarget.Recovery.supplied_erh
