import PrimeOrbQuaternionPolar29

open Lean
set_option maxHeartbeats 60000000 in
run_cmd do
  let env ← getEnv
  let K := env.toKernelEnv
  for owner in env.header.moduleNames do
    if owner.toString.contains "QuaternionTensor" then
      throwError "Unexpected import {owner}"
  for root in [``PrimeOrb.QuaternionScan.polar_iff,``PrimeOrb.QuaternionScan.two_sided] do
    let mut seen : Std.HashSet Name := ({} : Std.HashSet Name).insert root
    let mut todo := #[root]
    let mut i := 0
    let mut cross := #[]
    let mut axioms := #[]
    while i < todo.size do
      let n := todo[i]!
      i := i + 1
      let some c := K.find? n | throwError "Missing {n}"
      let some k := env.getModuleIdxFor? n | throwError "Missing owner of {n}"
      let m := env.header.moduleNames[k]!
      if let .axiomInfo _ := c then
        unless [`propext,`Quot.sound,`Classical.choice].contains n do
          throwError "Unexpected axiom {n}"
        axioms := axioms.push n
      if (`OAI).isPrefixOf n || (`OAI).isPrefixOf m then
        unless (`OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing).isPrefixOf n do
          throwError "Unexpected OAI dependency {n}"
        cross := cross.push n
      if (`PrimeOrb).isPrefixOf n then
        unless (`PrimeOrb.QuaternionScan).isPrefixOf n do
          throwError "Additional PrimeOrb dependency {n}"
      for d in c.getUsedConstantsAsSet do
        unless seen.contains d do
          seen := seen.insert d
          todo := todo.push d
    for n in [`PrimeOrb.QuaternionScan.polar,`PrimeOrb.QuaternionScan.arm_eq,
        `PrimeOrb.QuaternionScan.ray_eq,`FieldTarget.Spire.Block.fin,
        `FieldTarget.Spire.Block.fourth,`PrimeOrb.QuaternionScan.low_ordered,
        `FieldTarget.CylinderTest.Separates] do
      unless seen.contains n do throwError "Missing prerequisite {n}"
    logInfo m!"{root} visited {seen.size} declarations including root. Missing 0. Axioms {axioms}"
    logInfo m!"No QuaternionTensor import. All OAI dependencies ({cross.size}) {cross}"
    logInfo m!"All PrimeOrb names in QuaternionScan. Seven prerequisites present."
