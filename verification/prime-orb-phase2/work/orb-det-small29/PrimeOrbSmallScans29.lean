import PrimeOrbSmallFive29
import PrimeOrbFlagScans29

/-! # Carry small-width separators to the existing degree-four shared tests -/
namespace PrimeOrb.SmallCut
open FieldTarget FieldTarget.AxisTables FieldTarget.CylinderTest
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open PrimeOrb.QuaternionScan PrimeOrb.FlagScans PrimeOrb.Triangle.Minor
variable {w C : ℕ}

theorem reduce_height (hw : 3 ≤ w) (hu : w ≤ 12)
    (t : Fin (w+2) → Term w) (ht : ∀ i, Binary (t i)) (h : Separates C t) :
    Separates 33 t := by
  by_contra bad
  exact exact_excludes t ((small_iff hw hu t ht).mp bad) C h

theorem shared (hw : 3 ≤ w) (hu : w ≤ 12)
    (t : Fin (w+2) → Term w) (ht : ∀ i, Binary (t i)) (h : Separates C t) :
    Marked 33 t ∧ Doubled 33 t ∧ Shared 33 t :=
  joined (reduce_height hw hu t ht h)

theorem scans3 (t : Fin 5 → Term 3) (ht : ∀ i, Binary (t i)) :
    Marked 33 t ∧ Doubled 33 t ∧ Shared 33 t :=
  joined (at3 t ht)

theorem scans5 (t : Fin 7 → Term 5) (ht : ∀ i, Binary (t i)) :
    Marked 33 t ∧ Doubled 33 t ∧ Shared 33 t :=
  joined (at5 t ht)

#print axioms reduce_height
#print axioms shared
#print axioms scans3
#print axioms scans5
end PrimeOrb.SmallCut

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
  let req := [``PrimeOrb.Ordered.binary, ``PrimeOrb.Triangle.Minor.small_iff,
    ``PrimeOrb.FlagScans.joined, ``PrimeOrb.FlagScans.Shared,
    ``PrimeOrb.QuaternionScan.diagonal_iff, ``PrimeOrb.QuaternionScan.scan_iff]
  let cases : Array (Name × List Name) := #[
    (``PrimeOrb.SmallCut.scans3,``PrimeOrb.SmallCut.at3 :: req),
    (``PrimeOrb.SmallCut.scans5,``PrimeOrb.SmallCut.at5 :: req)]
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


