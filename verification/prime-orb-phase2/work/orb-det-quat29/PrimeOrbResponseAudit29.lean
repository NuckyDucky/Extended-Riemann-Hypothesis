import PrimeOrbResponseScan29

/-! Independent kernel-environment walks for the numerical and geometric conclusions. -/
open Lean
open PrimeOrb.ResponseArea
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
  let cases : Array (Name × List Name) := #[
    (``PrimeOrb.ResponseArea.normalization, [``PrimeOrb.QuaternionArea.mixed,
      ``PrimeOrb.QuaternionArea.chord, ``PrimeOrb.QuaternionArea.signed]),
    (``PrimeOrb.ResponseArea.preserve, [``PrimeOrb.Triangle.one_more,
      ``PrimeOrb.ResponseArea.transverse,``PrimeOrb.ResponseArea.separate]),
    (``PrimeOrb.ResponseArea.multiplicity,[``PrimeOrb.ResponseArea.rectangle,
      ``PrimeOrb.Triangle.one_more]),
    (``PrimeOrb.ResponseArea.Example.no_pair,[``PrimeOrb.ResponseArea.Example.value]),
    (``PrimeOrb.ResponseArea.exchange_jet,[``PrimeOrb.QuaternionArea.mixed,
      ``PrimeOrb.ResponseArea.exchange_det, ``PrimeOrb.SignedArea.fold]),
    (``PrimeOrb.ResponseArea.by_exchange,[``PrimeOrb.ResponseArea.separate,
      ``PrimeOrb.ResponseArea.exchange_iff]),
    (``PrimeOrb.ResponseArea.full_scan,[``PrimeOrb.ResponseArea.Example.witness,
      ``PrimeOrb.QuaternionArea.signed, ``PrimeOrb.SignedArea.fold,
      ``PrimeOrb.ResponseArea.exchange_det,``PrimeOrb.Triangle.one_more])]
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

#print axioms PrimeOrb.ResponseArea.full_scan
#print axioms PrimeOrb.ResponseArea.preserve
#print axioms PrimeOrb.ResponseArea.normalization

