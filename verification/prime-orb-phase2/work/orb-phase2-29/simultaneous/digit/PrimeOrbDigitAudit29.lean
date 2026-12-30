import PrimeOrbDigitBudget29

open Lean
set_option maxHeartbeats 60000000 in
run_cmd do
  let root := ``PrimeOrb.DigitBudget.lift
  let kernel := (← getEnv).toKernelEnv
  let must : List Name := [
    `PrimeOrb.DigitBudget.write,
    `PrimeOrb.DigitBudget.four,
    `PrimeOrb.DigitBudget.piece,
    `PrimeOrb.DigitBudget.expand,
    `PrimeOrb.DigitBudget.recover,
    `FieldTarget.CylinderTest.Tests,
    `FieldTarget.AxisTables.capacity,
    `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing.Term.casesOn,
    `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing.Term.rec]
  let reject : List Name := [
    `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing.Term.width,
    `PrimeOrb.Digits.lift,
    `PrimeOrb.Digits.piece,
    `FieldTarget.RootedPrice.local_rule,
    `FieldTarget.OrbMatrixInput.matrix_obstruction,
    `FieldTarget.OrbPriceInput.local_product,
    `PrimeOrb.Direct.separation_by_energy,
    `PrimeOrb.Direct.separation,
    `PrimeOrb.Descent.failed_patch_by_energy,
    `PrimeOrb.Flex.Path.compress,
    `OrbArithmetic.price_pair,
    `sorryAx]
  let mut todo := #[root]
  let mut i := 0
  let mut seen : Std.HashSet Name := ({} : Std.HashSet Name).insert root
  let mut oai := #[]
  let mut axs := #[]
  while i < todo.size do
    let n := todo[i]!
    i := i + 1
    let some c := kernel.find? n | throwError "Missing {n}"
    if let .axiomInfo _ := c then axs := axs.push n
    if (`OAI).isPrefixOf n then
      oai := oai.push n
      unless (`OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing).isPrefixOf n do
        throwError "Unexpected OAI dependency {n}"
    for m in c.getUsedConstantsAsSet do
      unless seen.contains m do
        seen := seen.insert m
        todo := todo.push m
  for n in axs do
    unless [`propext,`Quot.sound,`Classical.choice].contains n do throwError "Unexpected axiom {n}"
  logInfo m!"Root {root}, including root {seen.size}, missing 0, axioms {axs}"
  logInfo m!"All OAI names {oai}"
  for n in must do
    unless seen.contains n do throwError "Missing dependency {n}"
  for n in reject do
    if seen.contains n then throwError "Forbidden dependency {n}"
  logInfo m!"Checked {must.length} required and {reject.length} forbidden declarations."

