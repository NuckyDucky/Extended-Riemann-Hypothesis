import PrimeOrbSharedRows29

/- A fresh dependency walk of the actual checked exponential-list statement.
   Traverse both types and proof terms in the local DirectProbe environment. -/
open Lean
set_option maxHeartbeats 60000000 in
run_cmd do
  let root := ``PrimeOrb.PrivateTest.exponential
  let env ← getEnv
  let kernel := env.toKernelEnv
  let required : List Name := [
    `PrimeOrb.PrivateTest.edges_le,
    `PrimeOrb.PrivateTest.sparse,
    `PrimeOrb.PrivateTest.sparse_parity,
    `PrimeOrb.PrivateTest.cost_even,
    `PrimeOrb.PrivateTest.unweighted,
    `PrimeOrb.PrivateTest.separate,
    `PrimeOrb.PrivateTest.assemble,
    `PrimeOrb.PrivateTest.factors,
    `PrimeOrb.PrivateTest.trace_flip,
    `PrimeOrb.PrivateTest.valid,
    `PrimeOrb.PrivateTest.actual,
    `PrimeOrb.PrivateTest.capacity,
    `PrimeOrb.PrivateResidue.multiplier,
    `PrimeOrb.PrivateResidue.correct,
    `PrimeOrb.PrivateResidue.triangle,
    `PrimeOrb.PrivateResidue.small_diagonal,
    `PrimeOrb.PrivateResidue.triangular,
    `PrimeOrb.PrivateResidue.private_divisors,
    `FieldTarget.CylinderTest.Separates,
    `FieldTarget.CylinderShop.trace_split,
    `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing.Term.casesOn,
    `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing.Term.rec]
  let excluded : List Name := [
    `sorryAx,
    `FieldTarget.CylinderTest.read_bound,
    `FieldTarget.AxisTables.column_bound,
    `FieldTarget.CylinderShop.flip,
    `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing.Term.width,
    `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing.Term.e,
    `OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.X,
    `FieldTarget.AxisResidue.dyadic,
    `FieldTarget.CylinderTest.block,
    `FieldTarget.CylinderTest.fit,
    `FieldTarget.RootedPrice.local_rule,
    `FieldTarget.OrbMatrixInput.matrix_obstruction,
    `FieldTarget.OrbPriceInput.local_product,
    `PrimeOrb.Rows.matching,
    `PrimeOrb.Slots.windows,
    `PrimeOrb.Schedule.not_patch,
    `PrimeOrb.Slots.contradiction,
    `PrimeOrb.Descent.failed_patch,
    `PrimeOrb.Descent.failed_patch_by_energy,
    `PrimeOrb.Flex.Path.compress,
    `PrimeOrb.Flex.Path.advance,
    `PrimeOrb.Direct.separation,
    `PrimeOrb.Direct.separation_by_energy,
    `PrimeOrb.Direct.cannot_buy,
    `PrimeOrb.Direct.pair,
    `PrimeOrb.Direct.pair_by_energy,
    `OrbArithmetic.price_pair]
  let mut seen : Std.HashSet Name := ({} : Std.HashSet Name).insert root
  let mut todo := #[root]
  let mut i := 0
  let mut project := #[]
  let mut field := #[]
  let mut unexpected := #[]
  let mut axioms := #[]
  while i < todo.size do
    let name := todo[i]!
    i := i + 1
    let some ci := kernel.find? name | throwError "Missing declaration {name}"
    if let .axiomInfo _ := ci then axioms := axioms.push name
    let some ownerIdx := env.getModuleIdxFor? name | throwError "Missing owner {name}"
    let owner := env.header.moduleNames[ownerIdx]!
    if (`FieldTarget).isPrefixOf name then field := field.push name
    if (`OAI).isPrefixOf owner || (`OAI).isPrefixOf name then
      project := project.push name
      unless (`OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing).isPrefixOf name do
        unexpected := unexpected.push name
    for dep in ci.getUsedConstantsAsSet do
      unless seen.contains dep do
        seen := seen.insert dep
        todo := todo.push dep
  logInfo m!"{root} visited {seen.size} declarations including the root. Missing 0. Axioms {axioms}"
  logInfo m!"All OAI module or name matches ({project.size}) {project}"
  logInfo m!"All FieldTarget name matches ({field.size}) {field}"
  for n in axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains n do
      throwError "Unexpected axiom {n}"
  for n in excluded do
    if seen.contains n then throwError "Forbidden dependency {n}"
  for n in required do
    unless seen.contains n do throwError "Expected dependency missing {n}"
  unless unexpected.isEmpty do
    throwError "OAI dependencies outside Crossing {unexpected}"
  logInfo m!"Checked {required.length} required names and {excluded.length} exclusions. All OAI references are in Crossing."
