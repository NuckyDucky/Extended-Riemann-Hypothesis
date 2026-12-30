import PrimeOrbQuaternionArray29

/- Walk the imported types and values in the checked environment.
   Distinguish the declarations reachable from each theorem from
   everything the two imported libraries make available. -/
open Lean
set_option maxHeartbeats 180000000 in
run_cmd do
  let env ← getEnv
  let kernel := env.toKernelEnv
  for owner in env.header.moduleNames do
    if owner.toString.contains "QuaternionTensor" then
      throwError "Historical quaternion import {owner}"
  logInfo m!"The header has {env.header.moduleNames.size} modules and no QuaternionTensor import."
  let common : List Name := [
    `FieldTarget.CylinderTest.Separates,
    `FieldTarget.Spire.Block.fourth,
    `FieldTarget.Spire.Block.fin,
    `FieldTarget.Spire.Block.tile_eq,
    `FieldTarget.Spire.Second.jet_inj,
    `PrimeOrb.QuaternionScan.coeff_product,
    `PrimeOrb.QuaternionScan.low_ordered]
  let excluded : List Name := [
    `sorryAx,
    `PrimeOrb.Direct.pair,
    `PrimeOrb.Direct.pair_by_energy,
    `PrimeOrb.Direct.separation,
    `PrimeOrb.Direct.separation_by_energy,
    `PrimeOrb.Slots.windows,
    `PrimeOrb.Schedule.windows,
    `PrimeOrb.Slots.pointwise,
    `PrimeOrb.Flex.Path.compress,
    `PrimeOrb.Descent.failed_patch,
    `PrimeOrb.Descent.failed_patch_by_energy,
    `OrbArithmetic.price_pair,
    `PrimeOrb.Rows.matching,
    `PrimeOrb.Flex.Path.advance,
    `PrimeOrb.Slots.contradiction,
    `PrimeOrb.Schedule.not_patch]
  for root in [``PrimeOrb.QuaternionScan.separation_iff,
      ``PrimeOrb.QuaternionScan.doubled_iff,
      ``PrimeOrb.QuaternionScan.array_iff,
      ``PrimeOrb.QuaternionScan.price] do
    let isPrice := root == `PrimeOrb.QuaternionScan.price
    let req : List Name := common ++
      if root == `PrimeOrb.QuaternionScan.array_iff then [
        `PrimeOrb.QuaternionScan.total_eq,
        `PrimeOrb.QuaternionScan.ray_eq,
        `FieldTarget.CylinderShop.trace_split]
      else if root == `PrimeOrb.QuaternionScan.doubled_iff then [
        `FieldTarget.Spire.Block.early,
        `PrimeOrb.QuaternionScan.both_diff]
      else [
        `FieldTarget.Spire.Block.early,
        `PrimeOrb.QuaternionScan.scan_diff,
        `PrimeOrb.QuaternionScan.marked_iff] ++
        if isPrice then [`PrimeOrb.QuaternionScan.order_failure,
          `PrimeOrb.Direct.cannot_buy,
          `PrimeOrb.Four.pair,
          `PrimeOrb.Four.of_failure,
          `PrimeOrb.QuaternionScan.separation_iff] else []
    let mut seen : Std.HashSet Name := ({} : Std.HashSet Name).insert root
    let mut todo := #[root]
    let mut i := 0
    let mut project := #[]
    let mut owners : Std.HashSet Name := {}
    let mut unexpected := #[]
    let mut prime := #[]
    let mut axioms := #[]
    while i < todo.size do
      let name := todo[i]!
      i := i + 1
      let some ci := kernel.find? name | throwError "Missing declaration {name}"
      if let .axiomInfo _ := ci then axioms := axioms.push name
      let some ownerIdx := env.getModuleIdxFor? name | throwError "Missing owner {name}"
      let owner := env.header.moduleNames[ownerIdx]!
      if (`OAI).isPrefixOf owner || (`OAI).isPrefixOf name then
        project := project.push name
        owners := owners.insert owner
        unless (`OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing).isPrefixOf name do
          unexpected := unexpected.push name
      if (`PrimeOrb).isPrefixOf name && !(`PrimeOrb.QuaternionScan).isPrefixOf name then
        prime := prime.push name
      for dep in ci.getUsedConstantsAsSet do
        unless seen.contains dep do
          seen := seen.insert dep
          todo := todo.push dep
    logInfo m!"{root} visited {seen.size} declarations including root. Missing 0. Axioms {axioms}"
    logInfo m!"OAI references {project.size} in {owners.size} modules. Outside Crossing {unexpected.size}."
    if !isPrice then
      logInfo m!"Complete OAI owner or name matches {project}"
      unless unexpected.isEmpty do
        throwError "Unexpected OAI dependency {unexpected}"
    logInfo m!"Other PrimeOrb names {prime}"
    for n in axioms do
      unless [`propext, `Classical.choice, `Quot.sound].contains n do
        throwError "Unexpected axiom {n}"
    for n in excluded do
      if seen.contains n then throwError "Forbidden dependency {n}"
    for n in req do
      unless seen.contains n do throwError "Expected dependency missing {n}"
    logInfo m!"Checked {req.length} required names and {excluded.length} exclusions."

