import PrimeOrbBroadcastWitness29

/-! Inspect all imported declarations, including their types, for the
construction alone and for the strengthened failure criterion. -/
open Lean
open OAI.NumberTheory.Transcendence.Tensor.Diagonal

private def walk (env : Lean.Kernel.Environment) (root : Name) :
    Elab.Command.CommandElabM (Std.HashSet Name) := do
  let mut seen := ({} : Std.HashSet Name).insert root
  let mut todo := #[root]
  let mut i := 0
  while i < todo.size do
    let n := todo[i]!
    i := i+1
    let some ci := env.find? n | throwError "Missing declaration {n}"
    for dep in ci.getUsedConstantsAsSet do
      unless seen.contains dep do
        seen := seen.insert dep
        todo := todo.push dep
  return seen

set_option maxHeartbeats 80000000 in
run_cmd do
  let env := (← getEnv).toKernelEnv
  let common := [
    ``PrimeOrb.Broadcast.list,``PrimeOrb.Broadcast.disk,``PrimeOrb.Broadcast.sized,
    ``PrimeOrb.Broadcast.build,``Patch.Node.eval,``Patch.Node.small,
    ``Patch.Network.Joint.eval_graft,``Patch.Network.to_piece,
    ``Map.partition_eq,``LocalRule.abs_prod_wt]
  let group := [
    ``PrimeOrb.Broadcast.grouped,``PrimeOrb.Broadcast.words,``PrimeOrb.Broadcast.emit,
    ``PrimeOrb.Broadcast.low_support,``PrimeOrb.Broadcast.witness,``PrimeOrb.Broadcast.iff_large,
    ``Patch.exists_digits,``Map.abs_partition_le]
  let forbidden := [
    `sorryAx,`PrimeOrb.Leg,`PrimeOrb.Depth,`PrimeOrb.Descent,
    `PrimeOrb.Cofinal,`PrimeOrb.Barrier,`PrimeOrb.Slots,`PrimeOrb.Schedule,`FieldTarget,
    `OrbArithmetic,`OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Decoder,
    `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Thin,
    `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon]
  for root in [``PrimeOrb.Broadcast.failure,``PrimeOrb.Broadcast.price_window] do
    let seen ← walk env root
    for n in common do
      unless seen.contains n do throwError "Expected {n} in {root}"
    let by_digits := root == ``PrimeOrb.Broadcast.price_window
    for n in group do
      if seen.contains n != by_digits then throwError "Unexpected status of {n} in {root}"
    for n in seen do
      for banned in forbidden do
        if banned.isPrefixOf n then throwError "Forbidden dependency {n} in {root}"
    logInfo m!"{root} reached {seen.size} including root, missing 0, {forbidden.length} excluded prefixes, signed grouping {by_digits}"
