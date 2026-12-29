import PrimeOrbTriangleCore29
import PrimeOrbUnit29

/-! Inspect all reachable kernel constants, including type references.
Different root checks have separate visited sets. -/
open Lean

set_option maxHeartbeats 120000000 in
run_cmd do
  let banned := [`sorryAx, `OrbArithmetic.price_pair, `OrbArithmetic.price_exists,
    `FieldTarget.OrbMatrixInput.matrix_obstruction, `FieldTarget.OrbPriceInput.local_product,
    `FieldTarget.RootedPrice.obstruction, `FieldTarget.RootedPrice.direct,
    `FieldTarget.RootedPrice.cannot_buy, `FieldTarget.RootedPrice.nonTree,
    `PrimeOrb.Direct.pair, `PrimeOrb.Direct.pair_by_budget, `PrimeOrb.Direct.pair_by_energy,
    `PrimeOrb.Direct.separation, `PrimeOrb.Direct.separation_by_energy,
    `PrimeOrb.Slots.windows, `FieldTarget.CylinderTest.fit]
  let obs := [`OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing.Term.width,
    `FieldTarget.AxisTables.capacity, `FieldTarget.CylinderTest.read_bound]
  let cases : Array (Name × List Name) := #[
    (``PrimeOrb.Triangle.up_to_next, [``PrimeOrb.Triangle.first, ``PrimeOrb.Occupancy.full,
      ``PrimeOrb.Box.kernel, ``PrimeOrb.Rectangle.scale_power]),
    (``PrimeOrb.Triangle.at_two, [``PrimeOrb.Triangle.endpoint_two]),
    (``PrimeOrb.Triangle.Unit.witness, [``PrimeOrb.Triangle.Unit.identity]),
    (``PrimeOrb.Triangle.tests_iff, [``PrimeOrb.Triangle.restore, ``PrimeOrb.Triangle.with_light]),
    (``PrimeOrb.Triangle.core, [``PrimeOrb.Triangle.mod_light, ``PrimeOrb.Triangle.erase]),
    (``PrimeOrb.Triangle.forced_ratio, [``PrimeOrb.Triangle.rigid, ``PrimeOrb.Triangle.one_more])]
  let env := (← getEnv).toKernelEnv
  for (root,required) in cases do
    let mut seen : Std.HashSet Name := {}
    seen := seen.insert root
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
    for n in banned do
      if seen.contains n then throwError "{root} reaches forbidden {n}"
    for n in required do
      unless seen.contains n do throwError "{root} missing expected {n}"
    logInfo m!"{root}, {seen.size} including root, missing 0, excluded {banned.length}, required {required.length}, observed {obs.filter (fun n => seen.contains n)}"

#print axioms PrimeOrb.Triangle.up_to_next
#print axioms PrimeOrb.Triangle.at_two
#print axioms PrimeOrb.Triangle.Unit.witness
#print axioms PrimeOrb.Triangle.tests_iff
#print axioms PrimeOrb.Triangle.core
#print axioms PrimeOrb.Triangle.forced_ratio
