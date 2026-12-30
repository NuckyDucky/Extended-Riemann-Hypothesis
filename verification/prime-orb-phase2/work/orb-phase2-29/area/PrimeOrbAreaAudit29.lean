import PrimeOrbAreaConsumers29

open OAI.NumberTheory.Transcendence.Tensor.Diagonal
open private Map.Route.Partial.insert Map.Route.partial_univ
  from OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskRouting
open private Patch.Network.Joint.area_subst
  from OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchNetwork
open private Patch.Polygon.Approx.exact_expansion Patch.edge_expansion
  from OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchFinish


/- The imported old declarations are available. Check that the replacement
pair cannot reach any of them in the affected slice, even via a type. -/
open Lean
set_option maxHeartbeats 60000000 in
run_cmd do
  let root := ``PrimeOrb.AreaReplay.pair
  let env := (← getEnv).toKernelEnv
  let prohibited : List Name := [
    ``Map.Route.Partial.insert,
    ``Map.Route.partial_univ,
    ``Map.exists_routing,
    ``Map.Minor.contraction,
    ``SparseGenus.assemblyStep,
    ``HasOpenLift.assemblyStep,
    ``PrimeOrb.Slots.pointwise,
    ``PrimeOrb.Slots.contradiction,
    ``PrimeOrb.Slots.windows,
    ``Patch.Network.Joint.area_subst,
    ``Patch.Network.Joint.disk,
    ``Patch.Network.Joint.good,
    ``Patch.Decoder.finish,
    ``Patch.Thin.expand,
    ``Patch.Decoder.fork,
    ``Patch.Thin.fork,
    ``Patch.thin_wide,
    ``Patch.edge_expansion,
    ``Patch.Polygon.Approx.exact_expansion,
    ``Patch.Polygon.Approx.of_thin,
    ``Patch.thin_noncrossing,
    ``Patch.Polygon.Small.thin,
    ``PrimeOrb.Descent.descend_by_energy,
    ``PrimeOrb.Descent.straighten_by_energy,
    ``PrimeOrb.Descent.failed_patch_by_energy,
    ``PrimeOrb.Dense.fixed_by_energy,
    ``PrimeOrb.Dense.intervals_by_energy,
    ``PrimeOrb.Direct.separation_by_energy,
    ``PrimeOrb.Direct.failure_by_energy,
    ``PrimeOrb.Direct.pair_by_energy,
    ``Map.area_cons_closed,
    `FieldTarget.AxisTables.column_bound,
    `FieldTarget.AxisTables.scale,
    `FieldTarget.AxisTables.scale_contract,
    `FieldTarget.AxisTables.small,
    `FieldTarget.CylinderTest.fit,
    `FieldTarget.CylinderTest.read_bound,
    `FieldTarget.RootedPrice.local_rule,
    `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing.Term.width,
    `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon.Spot.approx,
    `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon.Spot.aux_card,
    `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon.Spot.child,
    `PrimeOrb.Dense.fixed,
    `PrimeOrb.Dense.intervals,
    `PrimeOrb.Descent.descend,
    `PrimeOrb.Descent.failed_patch,
    `PrimeOrb.Descent.straighten,
    `PrimeOrb.Direct.failure,
    `PrimeOrb.Direct.pair,
    `PrimeOrb.Direct.separation,
    `OrbArithmetic.price_exists,
    `OrbArithmetic.price_pair,
    `FieldTarget.OrbPriceInput.local_product,
    `FieldTarget.OrbMatrixInput.matrix_obstruction,
    `FieldTarget.RootedPrice.direct,
    `FieldTarget.RootedPrice.cannot_buy,
    `FieldTarget.RootedPrice.nonTree,
    `FieldTarget.RootedPrice.obstruction,
    `sorryAx,
    `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon.Spot.approx_by_budget,
    `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon.Spot.child_by_budget,
    `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Quad.drop,
    `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.energy_le,
    `PrimeOrb.Descent.descend_by_budget,
    `PrimeOrb.Descent.straighten_by_budget,
    `PrimeOrb.Descent.failed_patch_by_budget,
    `PrimeOrb.Dense.fixed_by_budget,
    `PrimeOrb.Dense.intervals_by_budget,
    `PrimeOrb.Direct.separation_by_budget,
    `PrimeOrb.Direct.failure_by_budget,
    `PrimeOrb.Direct.pair_by_budget,
    `PrimeOrb.RawWitness.raw_tests_fail,
    `PrimeOrb.RawWitness.raw_witness,
    `PrimeOrb.RawWitness.exact_widths,
    `PrimeOrb.PatchTransfer.tests_one,
    `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon.Spot.raw_child,
    `PrimeOrb.PatchGap.universal_iff]
  let required : List Name := [
    ``PrimeOrb.AreaReplay.routeInsert,
    ``PrimeOrb.AreaReplay.routeAll,
    ``PrimeOrb.AreaReplay.route,
    ``PrimeOrb.AreaReplay.contract,
    ``PrimeOrb.AreaReplay.sparse,
    ``PrimeOrb.AreaReplay.openLift,
    ``PrimeOrb.AreaReplay.pointwise,
    ``PrimeOrb.AreaReplay.slotsContradiction,
    ``PrimeOrb.AreaReplay.windows,
    ``PrimeOrb.AreaReplay.splice,
    ``PrimeOrb.AreaReplay.disk,
    ``PrimeOrb.AreaReplay.good,
    ``PrimeOrb.AreaReplay.finish,
    ``PrimeOrb.AreaReplay.expand,
    ``PrimeOrb.AreaReplay.decoderFork,
    ``PrimeOrb.AreaReplay.thinFork,
    ``PrimeOrb.AreaReplay.wide,
    ``PrimeOrb.AreaReplay.edgeExpansion,
    ``PrimeOrb.AreaReplay.exactExpansion,
    ``PrimeOrb.AreaReplay.approx,
    ``PrimeOrb.AreaReplay.noncrossing,
    ``PrimeOrb.AreaReplay.small,
    ``PrimeOrb.AreaReplay.descend,
    ``PrimeOrb.AreaReplay.straighten,
    ``PrimeOrb.AreaReplay.failedPatch,
    ``PrimeOrb.AreaReplay.fixed,
    ``PrimeOrb.AreaReplay.intervals,
    ``PrimeOrb.AreaReplay.separation,
    ``PrimeOrb.AreaReplay.failure,
    ``PrimeOrb.SignedArea.bridge,
    ``PrimeOrb.SignedArea.close,
    ``PrimeOrb.SignedArea.peel,
    ``PrimeOrb.SignedArea.graft,
    ``PrimeOrb.SignedArea.translate,
    ``PrimeHorn.Planimeter.closedArea,
    ``PrimeHorn.Planimeter.edge,
    ``PrimeOrb.SignedArea.fold,
    `FieldTarget.AxisTables.capacity,
    `FieldTarget.AxisTables.column_actual,
    `FieldTarget.AxisResidue.dyadic,
    `FieldTarget.RootedPrice.Fit,
    `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon.Spot.child_double,
    `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon.Spot.approx_by_energy,
    `PrimeOrb.Energy.least,
    `PrimeOrb.Energy.threshold,
    `PrimeOrb.Energy.bound,
    `PrimeOrb.Energy.chord,
    `PrimeOrb.Energy.total_load,
    `PrimeOrb.PatchGap.gaps,
    `PrimeOrb.PatchGap.load_iff,
    `PrimeOrb.PatchGap.drop_two,
    `PrimeOrb.Four.pair,
    `PrimeOrb.Direct.cannot_buy]
  let mut seen : Std.HashSet Name := ({} : Std.HashSet Name).insert root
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
  for n in prohibited do
    if seen.contains n then throwError "Forbidden dependency {n}"
  for n in required do
    unless seen.contains n do throwError "Missing expected dependency {n}"
  logInfo m!"{root} checked {seen.size} declarations including the root, missing 0, excluded {prohibited.length}, required {required.length}"
