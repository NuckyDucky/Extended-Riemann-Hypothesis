import Lean
import FocusedCylinder

/-!
Inspect theorem values in the checked environment. For every adjacent
pair (a, b), require a direct occurrence of b in a's proof term. A match
in the declaration type alone cannot pass this test.
-/
-- Compare the imported target with the explicit all-field statement by reduction.
example : ExtendedRiemannHypothesis.Statement =
    (∀ (F : Type) [Field F] [NumberField F],
      ∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧
        (∀ s : ℂ, 1 < s.re → Z s = (s - 1) * NumberField.dedekindZeta F s) ∧
        (∀ s : ℂ, 0 < s.re → Z s = 0 → s.re = 1 / 2)) := rfl

open Lean

private def checkPath (ns : List Name) : CoreM Unit := do
  let k := (← getEnv).checked.get
  unless ns.head? == some `FieldTarget.PrimePairs.FocusedCylinder.supplied_erh do
    throwError "unexpected root"
  for a in ns, b in ns.drop 1 do
    let some (.thmInfo th) := k.find? a | throwError "expected theorem {a}"
    let some (.thmInfo _) := k.find? b | throwError "expected theorem {b}"
    unless th.value.getUsedConstantsAsSet.contains b do
      throwError "missing proof reference from {a} to {b}"
  IO.println ("VALUE_PATH " ++ String.intercalate " -> " (ns.map toString))

#eval show CoreM Unit from do
  checkPath [
    `FieldTarget.PrimePairs.FocusedCylinder.supplied_erh,
    `FieldTarget.PrimePairs.FocusedCylinder.conclusion,
    `FieldTarget.PrimePairs.FocusedCylinder.strip,
    `FieldTarget.PrimePairs.FocusedCylinder.upper,
    `FieldTarget.PrimePairs.CylinderCertified.of_checks]
  checkPath [
    `FieldTarget.PrimePairs.FocusedCylinder.supplied_erh,
    `FieldTarget.PrimePairs.FocusedCylinder.conclusion,
    `FieldTarget.PrimePairs.FocusedCylinder.strip,
    `FieldTarget.PrimePairs.FocusedCylinder.upper,
    `FieldTarget.PrimePairs.FocusedCylinder.checks,
    `FieldTarget.PrimePairs.CylinderERH.reverse]
  checkPath [
    `FieldTarget.PrimePairs.FocusedCylinder.supplied_erh,
    `FieldTarget.PrimePairs.FocusedCylinder.conclusion,
    `FieldTarget.PrimePairs.FocusedCylinder.strip,
    `FieldTarget.PrimePairs.FocusedCylinder.lift_layer,
    `FieldTarget.PrimePairs.FocusedCylinder.lift_of_exact,
    `FieldTarget.PrimePairs.CylinderDet.exact_scale_pass]
  checkPath [
    `FieldTarget.PrimePairs.FocusedCylinder.supplied_erh,
    `FieldTarget.PrimePairs.FocusedCylinder.conclusion,
    `FieldTarget.PrimePairs.FocusedCylinder.strip,
    `FieldTarget.PrimePairs.FocusedCylinder.upper,
    `FieldTarget.OrbitFocused.cylinder,
    `FieldTarget.PrimePairs.SpireReader.cap_exact,
    `FieldTarget.PrimePairs.TurnReading.density_nonneg,
    `CylinderBand.Twelve.matrixRowTurn_eq,
    `CylinderBand.Twelve.row_dot]
  checkPath [
    `FieldTarget.PrimePairs.FocusedCylinder.supplied_erh,
    `FieldTarget.PrimePairs.FocusedCylinder.conclusion,
    `FieldTarget.PrimePairs.FocusedCylinder.strip,
    `FieldTarget.PrimePairs.FocusedCylinder.upper,
    `FieldTarget.OrbitFocused.cylinder,
    `SuperZeta.Moments.observations_exist]
  checkPath [
    `FieldTarget.PrimePairs.FocusedCylinder.supplied_erh,
    `FieldTarget.PrimePairs.FocusedCylinder.conclusion,
    `FieldTarget.PrimePairs.FocusedCylinder.strip,
    `FieldTarget.PrimePairs.FocusedCylinder.lift_layer,
    `FieldTarget.OrbitFocused.matrices,
    `FieldTarget.OrbitFocused.raw,
    `FieldTarget.OrbitFocused.from_inputs,
    `FieldTarget.OrbitJob.digit,
    `FieldTarget.OrbitJob.jobs,
    `FieldTarget.OrbitJob.geometry,
    `FieldTarget.OrbitGrid.optimal]
  checkPath [
    `FieldTarget.PrimePairs.FocusedCylinder.supplied_erh,
    `FieldTarget.PrimePairs.FocusedCylinder.conclusion,
    `FieldTarget.PrimePairs.FocusedCylinder.strip,
    `FieldTarget.PrimePairs.FocusedCylinder.lift_layer,
    `FieldTarget.OrbitFocused.matrices,
    `FieldTarget.OrbitFocused.raw,
    `FieldTarget.OrbitFocused.from_inputs,
    `FieldTarget.OrbitPrices.bounded,
    `FieldTarget.OrbitReadout.fixed,
    `FieldTarget.OrbitCatalyst.fixed,
    `FieldTarget.OrbitResidueBox.log_count,
    `FieldTarget.OrbitResidueBox.count]
  checkPath [
    `FieldTarget.PrimePairs.FocusedCylinder.supplied_erh,
    `FieldTarget.PrimePairs.FocusedCylinder.conclusion,
    `FieldTarget.PrimePairs.FocusedCylinder.strip,
    `FieldTarget.PrimePairs.FocusedCylinder.upper,
    `FieldTarget.PrimePairs.FocusedCylinder.checks,
    `FieldTarget.OrbitAnalyticTurn.turn]
  checkPath [
    `FieldTarget.PrimePairs.FocusedCylinder.supplied_erh,
    `FieldTarget.PrimePairs.FocusedCylinder.conclusion,
    `FieldTarget.PrimePairs.FocusedCylinder.boundary,
    `FieldTarget.OrbitReciprocity.analytic,
    `FieldTarget.OrbitReciprocity.reciprocity,
    `FieldTarget.OrbitReciprocity.of_l_theory]
  checkPath [
    `FieldTarget.PrimePairs.FocusedCylinder.supplied_erh,
    `FieldTarget.PrimePairs.FocusedCylinder.conclusion,
    `FieldTarget.PrimePairs.FocusedCylinder.strip,
    `FieldTarget.PrimePairs.FocusedCylinder.lift_layer,
    `FieldTarget.OrbitFocused.matrices,
    `FieldTarget.OrbitFocused.raw,
    `FieldTarget.OrbitFocused.input,
    `FieldTarget.OrbitIntegerPrice.restrict_iff]
  checkPath [
    `FieldTarget.PrimePairs.FocusedCylinder.supplied_erh,
    `FieldTarget.PrimePairs.FocusedCylinder.conclusion,
    `FieldTarget.PrimePairs.FocusedCylinder.strip,
    `FieldTarget.PrimePairs.FocusedCylinder.lift_layer,
    `FieldTarget.OrbitFocused.matrices,
    `FieldTarget.OrbitFocused.raw,
    `FieldTarget.OrbitFocused.from_inputs,
    `FieldTarget.OrbitIntegerPrice.at_embedding,
    `FieldTarget.OrbitIntegerPrice.local_product,
    `FieldTarget.OrbitIntegerPrice.thermalize]
  checkPath [
    `FieldTarget.PrimePairs.FocusedCylinder.supplied_erh,
    `FieldTarget.PrimePairs.FocusedCylinder.conclusion,
    `FieldTarget.PrimePairs.FocusedCylinder.boundary,
    `FieldTarget.OrbitReciprocity.analytic,
    `FieldTarget.OrbitReciprocity.of_reciprocity,
    `FieldTarget.OrbitReciprocity.over_complex,
    `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.hecke_hasResidues]
  checkPath [
    `FieldTarget.PrimePairs.FocusedCylinder.supplied_erh,
    `FieldTarget.PrimePairs.FocusedCylinder.conclusion,
    `FieldTarget.PrimePairs.FocusedCylinder.strip,
    `FieldTarget.PrimePairs.FocusedCylinder.lift_layer,
    `FieldTarget.OrbitFocused.matrices,
    `FieldTarget.OrbitFocused.raw,
    `FieldTarget.OrbitFocused.input,
    `OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.heightObstruction]
