import PrimeOrbUnequalScans29

/-!
Audit all twelve roots in one Lean environment. Follow both types and
values, including declarations outside the project. Record the complete
list from the Crossing interface and the other project declarations.
-/
open Lean
set_option maxHeartbeats 320000000 in
run_cmd do
  let env ← getEnv
  let kernel := env.toKernelEnv
  for owner in env.header.moduleNames do
    if owner.toString.contains "QuaternionTensor" then
      throwError "Historical quaternion import {owner}"
  logInfo m!"Header modules {env.header.moduleNames.size}. No QuaternionTensor import."
  let common : List Name := [
    `FieldTarget.CylinderTest.Separates,
    `PrimeOrb.Unequal.assemble,
    `PrimeOrb.Unequal.orient_choice,
    `PrimeOrb.Unequal.pad,
    `PrimeOrb.Unequal.paired,
    `PrimeOrb.Unequal.strips,
    `PrimeOrb.Flags.frame,
    `PrimeOrb.Unequal.build,
    `PrimeOrb.Flags.chooseOutput,
    `PrimeOrb.Flags.lastActive,
    `PrimeOrb.Flags.singleton,
    `PrimeOrb.Box.kernel,
    `PrimeOrb.UnequalFit.boxes,
    `PrimeOrb.Flags.split_at,
    `PrimeOrb.Flags.monotone,
    `PrimeOrb.Flags.normalize,
    `PrimeOrb.Sides.step,
    `PrimeOrb.Occupancy.recurrence,
    `FieldTarget.CylinderShop.trace_split,
    `PrimeOrb.Rectangle.reverse_cut,
    `PrimeOrb.Unequal.mask_bound,
    `PrimeOrb.Unequal.alphabets]
  let product : List Name := [
    `PrimeOrb.FlagScans.joined,
    `PrimeOrb.FlagScans.Shared,
    `PrimeOrb.QuaternionScan.marked_iff,
    `PrimeOrb.QuaternionScan.doubled_iff,
    `PrimeOrb.QuaternionScan.scan_diff,
    `PrimeOrb.QuaternionScan.both_diff,
    `PrimeOrb.QuaternionScan.low_ordered,
    `PrimeOrb.QuaternionScan.coeff_product,
    `FieldTarget.Spire.Block.fourth,
    `FieldTarget.Spire.Block.early,
    `FieldTarget.Spire.Block.fin,
    `FieldTarget.Spire.Block.tile_eq,
    `FieldTarget.Spire.Second.jet_inj]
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
    `PrimeOrb.Schedule.not_patch,
    `PrimeOrb.Direct.cannot_buy,
    `PrimeOrb.Four.pair,
    `PrimeOrb.QuaternionScan.price,
    `PrimeOrb.QuaternionScan.Recurring,
    `PrimeOrb.QuaternionScan.order_failure,
    `PrimeOrb.QuaternionScan.tests_iff,
    `PrimeOrb.QuaternionScan.separation_iff,
    `PrimeOrb.Flags.cuts,
    `PrimeOrb.Flags.transport,
    `PrimeOrb.Flags.make,
    `PrimeOrb.Flags.two,
    `PrimeOrb.LowHeight.boxes,
    `FieldTarget.CylinderTest.read_bound,
    `FieldTarget.AxisTables.column_bound,
    `OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.X,
    `FieldTarget.AxisResidue.dyadic,
    `FieldTarget.CylinderTest.block,
    `FieldTarget.CylinderTest.fit,
    `FieldTarget.RootedPrice.local_rule,
    `FieldTarget.OrbMatrixInput.matrix_obstruction,
    `FieldTarget.OrbPriceInput.local_product,
    `OrbArithmetic.price_exists,
    `PrimeOrb.Cofinal.separation,
    `PrimeOrb.Cofinal.pair,
    `PrimeOrb.Cofinal.from_schedule,
    `PrimeOrb.Direct.failure,
    `PrimeOrb.Descent.descend_by_energy,
    `PrimeOrb.Descent.straighten_by_energy,
    `PrimeOrb.Energy.bound,
    `PrimeOrb.Energy.cap,
    `PrimeOrb.Barrier.fixed_price,
    `PrimeOrb.Dense.intervals,
    `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.initial,
    `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Web.links,
    `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Web.link,
    `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.energy_le,
    `PrimeOrb.Flags.bound_mask,
    `PrimeOrb.Flags.oriented,
    `PrimeOrb.Flags.three_halves,
    `PrimeOrb.Flags.eight_fifths,
    `PrimeOrb.Halves.schedule,
    `PrimeOrb.Halves.tight,
    `PrimeOrb.Eighths.schedule,
    `PrimeOrb.Eighteenths.schedule]
  let mut allOAI : Std.HashSet Name := {}
  let mut allField : Std.HashSet Name := {}
  let mut allPrime : Std.HashSet Name := {}
  let mut allOwners : Std.HashSet Name := {}
  for (direct,scans,arith,orient) in [
      (``PrimeOrb.Unequal.height37, ``PrimeOrb.UnequalScans.height37,
       ``PrimeOrb.UnequalFit.height37, ``PrimeOrb.Flags.orient),
      (``PrimeOrb.Unequal.height27, ``PrimeOrb.UnequalScans.height27,
       ``PrimeOrb.UnequalFit.height27, ``PrimeOrb.Flags.orient),
      (``PrimeOrb.Unequal.height7286, ``PrimeOrb.UnequalScans.height7286,
       ``PrimeOrb.UnequalFit.height7286, ``PrimeOrb.Flags.orient),
      (``PrimeOrb.Unequal.height749, ``PrimeOrb.UnequalScans.height749,
       ``PrimeOrb.UnequalFit.height749, ``PrimeOrb.Flags.orient),
      (``PrimeOrb.Unequal.height65132, ``PrimeOrb.UnequalScans.height65132,
       ``PrimeOrb.UnequalFit.height65132, ``PrimeOrb.Flags.orient36),
      (``PrimeOrb.Unequal.height22775, ``PrimeOrb.UnequalScans.height22775,
       ``PrimeOrb.UnequalFit.height22775, ``PrimeOrb.Flags.orient36)] do
    for root in [direct,scans] do
      let req := [arith,orient] ++ common ++
        (if orient == `PrimeOrb.Flags.orient36 then [`PrimeOrb.Eighteenths.first_radius] else []) ++
        (if root == scans then direct :: product else [])
      let mut seen : Std.HashSet Name := ({} : Std.HashSet Name).insert root
      let mut todo := #[root]
      let mut i := 0
      let mut project : Nat := 0
      let mut field : Nat := 0
      let mut prime : Nat := 0
      let mut axioms := #[]
      while i < todo.size do
        let name := todo[i]!
        i := i + 1
        let some ci := kernel.find? name | throwError "Missing declaration {name}"
        if let .axiomInfo _ := ci then axioms := axioms.push name
        let some ownerIdx := env.getModuleIdxFor? name | throwError "Missing owner {name}"
        let owner := env.header.moduleNames[ownerIdx]!
        if (`OAI).isPrefixOf owner || (`OAI).isPrefixOf name then
          project := project + 1
          allOAI := allOAI.insert name
          allOwners := allOwners.insert owner
          unless (`OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing).isPrefixOf name do
            throwError "Unexpected OAI dependency {name} in {owner}"
        if (`FieldTarget).isPrefixOf name then
          field := field + 1
          allField := allField.insert name
        if (`PrimeOrb).isPrefixOf name then
          prime := prime + 1
          allPrime := allPrime.insert name
          if root == direct && (`PrimeOrb.QuaternionScan).isPrefixOf name then
            throwError "Unexpected scan in a non-scan height {name}"
        for dep in ci.getUsedConstantsAsSet do
          unless seen.contains dep do
            seen := seen.insert dep
            todo := todo.push dep
      logInfo m!"ROOT {root} count {seen.size} missing 0 OAI {project} FieldTarget {field} PrimeOrb {prime} axioms {axioms}"
      for n in axioms do
        unless [`propext,`Classical.choice,`Quot.sound].contains n do
          throwError "Unexpected axiom {n}"
      for n in excluded do
        if seen.contains n then throwError "Forbidden dependency {n}"
      let missing := req.filter fun n => !seen.contains n
      unless missing.isEmpty do throwError "Expected dependencies missing {missing}"
      logInfo m!"Checked {req.length} required names and {excluded.length} exclusions."
  logInfo m!"All OAI owners {allOwners.toArray}"
  logInfo m!"All OAI names {allOAI.toArray}"
  logInfo m!"All FieldTarget names {allField.toArray}"
  logInfo m!"All PrimeOrb names {allPrime.toArray}"



