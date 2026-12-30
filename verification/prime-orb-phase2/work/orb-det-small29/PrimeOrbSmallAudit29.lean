import PrimeOrbSmallFive29

/-! Independent kernel-environment walks for the numerical and geometric conclusions. -/
open Lean
open PrimeOrb.SmallCut
set_option maxHeartbeats 180000000 in
run_cmd do
  let forbidden : List Name := [
    `sorryAx, `OrbArithmetic.price_pair, `OrbArithmetic.price_exists,
    `FieldTarget.OrbMatrixInput.matrix_obstruction, `FieldTarget.OrbPriceInput.local_product,
    `FieldTarget.RootedPrice.obstruction, `FieldTarget.RootedPrice.direct,
    `FieldTarget.RootedPrice.cannot_buy, `FieldTarget.RootedPrice.nonTree,
    `PrimeOrb.Direct.pair, `PrimeOrb.Direct.pair_by_budget, `PrimeOrb.Direct.pair_by_energy,
    `PrimeOrb.Direct.separation, `PrimeOrb.Direct.separation_by_energy,
    `PrimeOrb.Slots.windows, `FieldTarget.CylinderTest.fit, `PrimeOrb.Triangle.rigid,
    `PrimeOrb.Triangle.forced_ratio]
  let watch := [`OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing.Term.width,
    `FieldTarget.AxisTables.capacity,`FieldTarget.CylinderTest.read_bound]
  let req := [``PrimeOrb.Ordered.binary,``PrimeOrb.Rectangle.reverse_cut,
    ``PrimeOrb.Triangle.Minor.small_iff,``PrimeOrb.Triangle.Minor.exact_excludes,
    ``PrimeOrb.Triangle.Minor.budget_twelve, ``PrimeOrb.SmallCut.floor_cost]
  let cases : Array (Name × List Name) := #[
    (``PrimeOrb.SmallCut.at3,req),(``PrimeOrb.SmallCut.at5,req)]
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
    for n in forbidden do
      if seen.contains n then throwError "Forbidden dependency {n}"
    for n in required do
      unless seen.contains n do throwError "Missing expected dependency {n}"
    logInfo m!"{root} including root {seen.size}, missing 0, excluded {forbidden.length}, required {required.length}, observed {watch.filter (fun n => seen.contains n)}"

#print axioms PrimeOrb.SmallCut.at3
#print axioms PrimeOrb.SmallCut.at5

