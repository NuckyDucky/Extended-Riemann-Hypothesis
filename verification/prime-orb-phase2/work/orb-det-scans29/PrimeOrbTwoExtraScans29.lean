import PrimeOrbTwoExtra29
import PrimeOrbFlagScans29

/-! # One common mark through two extra columns
The same integer mark passes both quaternion tests on every reading and
fails both on the target. The witness bound is unchanged. -/
namespace PrimeOrb.TwoExtra
open FieldTarget FieldTarget.AxisTables FieldTarget.CylinderTest
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open PrimeOrb.QuaternionScan PrimeOrb.FlagScans
variable {w r : ℕ}

theorem scans (hw : 3 ≤ w) (t : Fin r → Term w) (ht : ∀ i, Binary (t i))
    (size : r ≤ w+2) : Marked 33 t ∧ Doubled 33 t ∧ Shared 33 t :=
  FlagScans.joined (through hw t ht size)

theorem marked (hw : 3 ≤ w) (t : Fin r → Term w) (ht : ∀ i, Binary (t i))
    (size : r ≤ w+2) : Marked 33 t :=
  (scans hw t ht size).1

theorem doubled (hw : 3 ≤ w) (t : Fin r → Term w) (ht : ∀ i, Binary (t i))
    (size : r ≤ w+2) : Doubled 33 t :=
  (scans hw t ht size).2.1

theorem shared (hw : 3 ≤ w) (t : Fin r → Term w) (ht : ∀ i, Binary (t i))
    (size : r ≤ w+2) : Shared 33 t :=
  (scans hw t ht size).2.2

end PrimeOrb.TwoExtra

#print axioms PrimeOrb.TwoExtra.scans
#print axioms PrimeOrb.TwoExtra.marked
#print axioms PrimeOrb.TwoExtra.doubled
#print axioms PrimeOrb.TwoExtra.shared

/-! Type and value dependency checks on each conclusion. -/
open Lean
open PrimeOrb.TwoExtra
set_option maxHeartbeats 250000000 in
run_cmd do
  let forbidden : List Name := [
    `sorryAx, `OrbArithmetic.price_pair, `OrbArithmetic.price_exists,
    `FieldTarget.OrbMatrixInput.matrix_obstruction, `FieldTarget.OrbPriceInput.local_product,
    `FieldTarget.RootedPrice.obstruction, `FieldTarget.RootedPrice.direct,
    `FieldTarget.RootedPrice.cannot_buy, `FieldTarget.RootedPrice.nonTree,
    `PrimeOrb.Direct.pair, `PrimeOrb.Direct.pair_by_budget, `PrimeOrb.Direct.pair_by_energy,
    `PrimeOrb.Direct.separation, `PrimeOrb.Direct.separation_by_energy,
    `PrimeOrb.Slots.windows, `FieldTarget.CylinderTest.fit, `PrimeOrb.Triangle.rigid,
    `PrimeOrb.Triangle.forced_ratio, `PrimeOrb.TwoExtra.next_ratio]
  let watch := [`OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing.Term.width,
    `FieldTarget.AxisTables.capacity,`FieldTarget.CylinderTest.read_bound]
  let req := [``PrimeOrb.Ordered.binary, ``PrimeOrb.Triangle.Minor.small_iff,
    ``PrimeOrb.FlagScans.joined, ``PrimeOrb.FlagScans.Shared,
    ``PrimeOrb.QuaternionScan.diagonal_iff, ``PrimeOrb.QuaternionScan.scan_iff]
  let branches : List Name := [``PrimeOrb.TwoExtra.through, ``PrimeOrb.TwoExtra.all,
    ``PrimeOrb.QuaternionScan.marked_iff, ``PrimeOrb.QuaternionScan.doubled_iff,
    ``PrimeOrb.RowPeak.two_more,
    ``PrimeOrb.SmallCut.at3,
    ``PrimeOrb.SmallCut.at4,
    ``PrimeOrb.SmallCut.at5,
    ``PrimeOrb.SmallCut.at6,
    ``PrimeOrb.SmallCut.at7,
    ``PrimeOrb.SmallCut.at8,
    ``PrimeOrb.SmallCut.at9,
    ``PrimeOrb.SmallCut.at10,
    ``PrimeOrb.SmallCut.at11,
    ``PrimeOrb.SmallCut.at12]
  let cases : Array (Name × List Name) := #[
    (``PrimeOrb.TwoExtra.scans, branches ++ req),
    (``PrimeOrb.TwoExtra.marked, ``PrimeOrb.TwoExtra.scans :: (branches ++ req)),
    (``PrimeOrb.TwoExtra.doubled, ``PrimeOrb.TwoExtra.scans :: (branches ++ req)),
    (``PrimeOrb.TwoExtra.shared, ``PrimeOrb.TwoExtra.scans :: (branches ++ req))]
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


