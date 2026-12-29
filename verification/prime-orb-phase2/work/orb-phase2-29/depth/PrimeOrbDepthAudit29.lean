import PrimeOrbDepth29

/-! Full declaration check including types, bodies and the imported side.
The closed dependency set must be exactly the union of the conditional
price, the selected Barrier.failure proof and the closed declaration. -/
open Lean

private def visit (env : Lean.Kernel.Environment) (root : Name)
    (prior : Std.HashSet Name := {}) : Elab.Command.CommandElabM (Std.HashSet Name) := do
  let mut seen := prior.insert root
  let mut todo := #[root]
  let mut i := 0
  while i < todo.size do
    let n := todo[i]!
    i := i + 1
    let some ci := env.find? n | throwError "Missing declaration {n}"
    for dep in ci.getUsedConstantsAsSet do
      unless seen.contains dep do
        seen := seen.insert dep
        todo := todo.push dep
  return seen

set_option maxHeartbeats 80000000 in
run_cmd do
  let env := (← getEnv).toKernelEnv
  let pair := ``PrimeOrb.Depth.pair
  let closed := ``PrimeOrb.Depth.closed
  let failure := ``PrimeOrb.Barrier.failure
  let required := [
    ``PrimeOrb.Depth.separation, ``PrimeOrb.Depth.failed_patch, ``PrimeOrb.Depth.clip_list,
    ``PrimeOrb.Depth.straighten, ``PrimeOrb.Depth.descend, ``PrimeOrb.Depth.denominator,
    ``PrimeOrb.Depth.list_iff, ``PrimeOrb.Depth.initial, ``PrimeOrb.Depth.eight,
    ``PrimeOrb.Depth.one_terminal, ``PrimeOrb.Depth.range_le, ``PrimeOrb.Depth.pick,
    ``PrimeOrb.Depth.internal_total, ``PrimeOrb.Depth.terminal_total, ``PrimeOrb.Depth.total_eq,
    ``PrimeOrb.Depth.rot_fee, ``PrimeOrb.Depth.links, ``PrimeOrb.Depth.short_eq,
    ``PrimeOrb.Cut.thin, ``PrimeOrb.Cut.approximate, ``PrimeOrb.Energy.least,
    ``PrimeOrb.Grid.dyadic, ``PrimeOrb.Grid.rule, ``PrimeOrb.Grid.narrow,
    ``PrimeOrb.Cofinal.quotient, ``PrimeOrb.Cofinal.from_tests,
    ``PrimeOrb.Direct.cannot_buy, ``PrimeOrb.Four.pair,
    ``OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon.Spot.approx_by_energy,
    ``OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon.Spot.child_double,
    ``OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.SeparableAt.mask,
    ``FieldTarget.AxisTables.capacity]
  let forbidden := [
    `sorryAx, `OrbArithmetic.price_pair, `OrbArithmetic.price_exists,
    `PrimeOrb.Cofinal.separation, `PrimeOrb.Cofinal.pair, `PrimeOrb.Cofinal.from_schedule,
    `PrimeOrb.Direct.pair, `PrimeOrb.Direct.pair_by_energy, `PrimeOrb.Direct.failure,
    `PrimeOrb.Descent.failed_patch, `PrimeOrb.Descent.failed_patch_by_energy,
    `PrimeOrb.Descent.descend_by_energy, `PrimeOrb.Descent.straighten_by_energy,
    `PrimeOrb.Energy.bound, `PrimeOrb.Energy.cap, `PrimeOrb.Barrier.fixed_price,
    `PrimeOrb.Dense.intervals, `PrimeOrb.Slots.windows,
    `FieldTarget.AxisResidue.dyadic, `FieldTarget.CylinderTest.fit,
    `FieldTarget.RootedPrice.local_rule,
    `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.initial,
    `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Web.links,
    `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Web.link,
    `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.energy_le]
  let base ← visit env pair
  for n in required do
    unless base.contains n do throwError "Expected {n} in the conditional route"
  for n in base do
    if (`PrimeOrb.Barrier).isPrefixOf n || (`PrimeOrb.Slots).isPrefixOf n ||
        (`PrimeOrb.Schedule).isPrefixOf n then
      throwError "Unexpected schedule in conditional route at {n}"
  let expanded ← visit env failure base
  let some ci := env.find? closed | throwError "Missing closed endpoint"
  let direct := ci.getUsedConstantsAsSet
  unless direct.contains pair && direct.contains failure do
    throwError "Closed endpoint must directly invoke both suppliers"
  for n in direct do
    unless expanded.contains n do throwError "Additional closed supplier {n}"
  unless expanded.contains ``PrimeOrb.Slots.pointwise do
    throwError "Expected the existing schedule supplier"
  for n in forbidden do
    if expanded.contains n then throwError "Forbidden dependency {n}"
  for n in expanded do
    if (`PrimeOrb.Fast).isPrefixOf n then throwError "Fast dependency {n}"
    if let .str (.str (.str _ "Polygon") "Approx") "exact_expansion" := n then
      throwError "Old clip consumer {n}"
  let grammar := `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.Correct.exact_expansion
  logInfo m!"Grammar.Params.Correct.exact_expansion in conditional {base.contains grammar}, closed {expanded.contains grammar}"
  logInfo m!"{pair} reached {base.size} declarations including root, required {required.length}, missing 0, no Barrier, Slots or Schedule"
  logInfo m!"{closed} reached {expanded.size + 1} including root, exclusions {forbidden.length} plus Fast and Polygon.Approx.exact_expansion, missing 0"
  logInfo m!"Extra suppliers from Barrier.failure only, {expanded.size - base.size} additional dependencies"
