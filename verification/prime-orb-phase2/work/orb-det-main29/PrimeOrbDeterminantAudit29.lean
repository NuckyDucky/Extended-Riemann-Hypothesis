import PrimeOrbChainArea29
import PrimeOrbPencilInteger29
import PrimeOrbStair29

/-! Reachability checks over both declaration types and values in the
combined Lean environment. Each root starts with its own visited set. -/
open Lean
set_option maxHeartbeats 280000000 in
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
    (``PrimeOrb.TwoExtra.through,[``PrimeOrb.TwoExtra.all,
      ``PrimeOrb.SmallCut.at3, ``PrimeOrb.SmallCut.at4, ``PrimeOrb.SmallCut.at5,
      ``PrimeOrb.SmallCut.at6, ``PrimeOrb.SmallCut.at7, ``PrimeOrb.SmallCut.at8,
      ``PrimeOrb.SmallCut.at9, ``PrimeOrb.SmallCut.at10, ``PrimeOrb.SmallCut.at11,
      ``PrimeOrb.SmallCut.at12, ``PrimeOrb.Flags.padded, ``PrimeOrb.SmallCut.certificate,
      ``PrimeOrb.Triangle.Minor.small_iff,``PrimeOrb.RowPeak.two_more, ``PrimeOrb.Sides.edge]),
    (``PrimeOrb.Determinant.sharp,[``PrimeOrb.TwoExtra.all,``PrimeOrb.Determinant.needed,
      ``PrimeOrb.Triangle.Minor.visible_of_bits,``PrimeOrb.ResponseArea.exchange_det,
      ``PrimeOrb.QuaternionArea.signed]),
    (``PrimeOrb.Chain.boundary,[``PrimeOrb.Chain.threshold,``PrimeOrb.Chain.independent,
      ``PrimeOrb.Chain.unit_separator,``PrimeOrb.ResponseArea.exchange_det]),
    (``PrimeOrb.Chain.below,[``PrimeOrb.Chain.threshold,``PrimeOrb.ResponseArea.exchange_det]),
    (``PrimeOrb.Pencil.four,[``PrimeOrb.Pencil.stair_rank,``PrimeOrb.Pencil.escape,
      ``PrimeOrb.Pencil.separate33,``PrimeOrb.QuaternionArea.signed]),
    (``PrimeOrb.Pencil.obstruction,[``PrimeOrb.Pencil.divides,``PrimeOrb.Pencil.strip,
      ``PrimeOrb.Pencil.escape,``PrimeOrb.Pencil.integer_law,``PrimeOrb.Pencil.everywhere])]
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

#print axioms PrimeOrb.TwoExtra.through
#print axioms PrimeOrb.Determinant.sharp
#print axioms PrimeOrb.Chain.boundary
#print axioms PrimeOrb.Chain.below
#print axioms PrimeOrb.Pencil.four
#print axioms PrimeOrb.Pencil.obstruction
