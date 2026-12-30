import PrimeOrbQuaternionPrice29

open PrimeOrb.AreaFull PrimeOrb.QuaternionPrice

/- The imported old declarations are available. Check that the replacement
pair cannot reach any of them in the affected slice, even via a type. -/
open Lean
set_option maxHeartbeats 60000000 in
run_cmd do
  let root := ``PrimeOrb.QuaternionPrice.pair
  let modules := (← getEnv).header.moduleNames
  for m in modules do
    if m.toString.contains "QuaternionTensor" then throwError "forbidden import {m}"
  for m in [`PaintPath, `PaintSecond, `CylinderPlanimeter] do
    unless modules.contains m do throwError "missing module {m}"
  let env := (← getEnv).toKernelEnv
  let replaced := consumers.filter (fun x => (env.find? (fresh x)).isSome)
  unless replaced.length == 29 do throwError "unexpected count {replaced.length}"
  let prohibited : List Name := consumers ++ inputs.map Prod.fst ++ replaced.map destination ++ [
    ``PrimeOrb.SignedArea.close,
    ``PrimeOrb.SignedArea.graft,
    ``PrimeOrb.SignedArea.translate,
    ``PrimeOrb.AreaFull.pair,
    `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.wedge_flip,
    `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.wedge_add,
    `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.wedge_self,
    `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.wedge_neg,
    `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.sum_map_neg,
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
  let prior := (inputs.map Prod.snd).filter (fun n =>
    n != ``PrimeOrb.SignedArea.close && n != ``PrimeOrb.SignedArea.graft)
  let required : List Name := (consumers.map fun x =>
      if (env.find? (fresh x)).isSome then fresh x else destination x) ++ prior ++ [
    ``PrimeOrb.QuaternionArea.graft,
    ``PrimeOrb.QuaternionArea.close,
    ``PrimeOrb.QuaternionArea.signed,
    ``PrimeOrb.QuaternionArea.integral,
    ``PrimeOrb.QuaternionArea.expansion,
    ``PrimeOrb.QuaternionArea.to_path,
    ``PrimeOrb.QuaternionArea.close_coefficient,
    ``FieldTarget.Spire.Second.planimeter,
    ``FieldTarget.Spire.Second.open_path,
    ``FieldTarget.Spire.Second.stroke,
    ``FieldTarget.Spire.Second.jet_mul,
    ``PrimeOrb.SignedArea.bridge,
    ``PrimeOrb.SignedArea.peel,
    ``PrimeOrb.SignedArea.flatten,
    ``PrimeOrb.SignedArea.covariant,
    ``PrimeHorn.Planimeter.closedArea,
    ``PrimeHorn.Planimeter.edge,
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
