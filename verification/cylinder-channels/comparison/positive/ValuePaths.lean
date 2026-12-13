import Lean
import GuardedCylinder

/-!
Inspect theorem values in the checked environment. For every adjacent
pair (a, b), require a direct occurrence of b in a's proof term. A match
in the declaration type alone cannot pass this test.
-/
open Lean

private def checkPath (ns : List Name) : CoreM Unit := do
  let k := (← getEnv).checked.get
  unless ns.head? == some `FieldTarget.PrimePairs.GuardedCylinder.supplied_erh do
    throwError "unexpected root"
  for a in ns, b in ns.drop 1 do
    let some (.thmInfo th) := k.find? a | throwError "expected theorem {a}"
    let some (.thmInfo _) := k.find? b | throwError "expected theorem {b}"
    unless th.value.getUsedConstantsAsSet.contains b do
      throwError "missing proof reference from {a} to {b}"
  IO.println ("VALUE_PATH " ++ String.intercalate " -> " (ns.map toString))

#eval show CoreM Unit from do
  checkPath [
    `FieldTarget.PrimePairs.GuardedCylinder.supplied_erh,
    `FieldTarget.PrimePairs.GuardedCylinder.conclusion,
    `FieldTarget.PrimePairs.GuardedCylinder.strip,
    `FieldTarget.PrimePairs.GuardedCylinder.upper,
    `FieldTarget.OrbitGuard.cylinder,
    `FieldTarget.OrbitGuard.all_matrices,
    `FieldTarget.OrbitGuard.raw,
    `FieldTarget.OrbitGuard.sufficient,
    `FieldTarget.OrbitPrices.prices,
    `OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice.exists_pf,
    `OAI.NumberTheory.ExtendedRiemannHypothesis.Price.localProductFormula,
    `OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.exists_price,
    `OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.heightObstruction]
  checkPath [
    `FieldTarget.PrimePairs.GuardedCylinder.supplied_erh,
    `FieldTarget.PrimePairs.GuardedCylinder.conclusion,
    `FieldTarget.PrimePairs.CylinderDirect.boundary,
    `FieldTarget.PrimePairs.PaintedTower.analytic,
    `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.frobAnalytic,
    `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.hecke_hasResidues]
  checkPath [
    `FieldTarget.PrimePairs.GuardedCylinder.supplied_erh,
    `FieldTarget.PrimePairs.GuardedCylinder.conclusion,
    `FieldTarget.PrimePairs.GuardedCylinder.strip,
    `FieldTarget.PrimePairs.GuardedCylinder.upper,
    `FieldTarget.OrbitGuard.cylinder,
    `FieldTarget.OrbitGuard.all_matrices,
    `FieldTarget.OrbitGuard.raw,
    `FieldTarget.OrbitJob.digit,
    `FieldTarget.OrbitJob.jobs,
    `FieldTarget.OrbitJob.geometry,
    `FieldTarget.OrbitGrid.optimal]
  checkPath [
    `FieldTarget.PrimePairs.GuardedCylinder.supplied_erh,
    `FieldTarget.PrimePairs.GuardedCylinder.conclusion,
    `FieldTarget.PrimePairs.GuardedCylinder.strip,
    `FieldTarget.PrimePairs.GuardedCylinder.upper,
    `FieldTarget.OrbitGuard.cylinder,
    `FieldTarget.OrbitGuard.all_matrices,
    `FieldTarget.OrbitGuard.raw,
    `FieldTarget.OrbitGuard.sufficient,
    `FieldTarget.OrbitPrices.prices,
    `FieldTarget.OrbitPrices.bounded,
    `FieldTarget.OrbitReadout.fixed,
    `FieldTarget.OrbitCatalyst.fixed,
    `FieldTarget.OrbitResidueBox.log_count,
    `FieldTarget.OrbitResidueBox.count]
  checkPath [
    `FieldTarget.PrimePairs.GuardedCylinder.supplied_erh,
    `FieldTarget.PrimePairs.GuardedCylinder.conclusion,
    `FieldTarget.PrimePairs.GuardedCylinder.strip,
    `FieldTarget.PrimePairs.GuardedCylinder.upper,
    `FieldTarget.OrbitGuard.cylinder,
    `FieldTarget.PrimePairs.SpireReader.cap_exact,
    `FieldTarget.PrimePairs.TurnReading.density_nonneg,
    `CylinderBand.Twelve.matrixRowTurn_eq,
    `CylinderBand.Twelve.row_dot]
  checkPath [
    `FieldTarget.PrimePairs.GuardedCylinder.supplied_erh,
    `FieldTarget.PrimePairs.GuardedCylinder.conclusion,
    `FieldTarget.PrimePairs.GuardedCylinder.strip,
    `FieldTarget.PrimePairs.GuardedCylinder.upper,
    `FieldTarget.OrbitGuard.cylinder,
    `SuperZeta.Moments.observations_exist]
  checkPath [
    `FieldTarget.PrimePairs.GuardedCylinder.supplied_erh,
    `FieldTarget.PrimePairs.GuardedCylinder.conclusion,
    `FieldTarget.PrimePairs.GuardedCylinder.strip,
    `FieldTarget.PrimePairs.GuardedCylinder.lift_layer,
    `FieldTarget.PrimePairs.AnySelector.lift_of_exact,
    `FieldTarget.PrimePairs.CylinderDet.exact_scale_pass]
  checkPath [
    `FieldTarget.PrimePairs.GuardedCylinder.supplied_erh,
    `FieldTarget.PrimePairs.GuardedCylinder.conclusion,
    `FieldTarget.PrimePairs.GuardedCylinder.strip,
    `FieldTarget.PrimePairs.GuardedCylinder.upper,
    `FieldTarget.PrimePairs.CylinderCertified.of_checks]
  checkPath [
    `FieldTarget.PrimePairs.GuardedCylinder.supplied_erh,
    `FieldTarget.PrimePairs.GuardedCylinder.conclusion,
    `FieldTarget.PrimePairs.GuardedCylinder.strip,
    `FieldTarget.PrimePairs.GuardedCylinder.upper,
    `FieldTarget.PrimePairs.GuardedCylinder.checks,
    `FieldTarget.PrimePairs.CylinderERH.reverse]
