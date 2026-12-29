import PrimeOrbQuaternionTwo29

open Lean
set_option maxHeartbeats 40000000 in
run_cmd do
  let env ← getEnv
  let K := env.toKernelEnv
  for owner in env.header.moduleNames do
    if owner.toString.contains "QuaternionTensor" then
      throwError "Unexpected import {owner}"
  let root := ``PrimeOrb.QuaternionScan.Two.false_positive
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
      unless (`PrimeOrb.Triangle.Unit).isPrefixOf n || (`PrimeOrb.QuaternionScan).isPrefixOf n do
        throwError "Additional PrimeOrb dependency {n}"
    for d in c.getUsedConstantsAsSet do
      unless seen.contains d do
        seen := seen.insert d
        todo := todo.push d
  for n in [`PrimeOrb.Triangle.Unit.identity,`PrimeOrb.Triangle.Unit.binary,
      `PrimeOrb.Triangle.Unit.fails,`PrimeOrb.QuaternionScan.both_iff,
      `FieldTarget.Spire.Block.early,`FieldTarget.Spire.Block.fourth,
      `FieldTarget.CylinderTest.Separates] do
    unless seen.contains n do throwError "Missing prerequisite {n}"
  logInfo m!"{root} visited {seen.size} declarations including root. Missing 0. Axioms {axioms}"
  logInfo m!"No QuaternionTensor import. All OAI dependencies ({cross.size}) {cross}"
  logInfo m!"All PrimeOrb names in Triangle.Unit or QuaternionScan. Seven prerequisites present."

