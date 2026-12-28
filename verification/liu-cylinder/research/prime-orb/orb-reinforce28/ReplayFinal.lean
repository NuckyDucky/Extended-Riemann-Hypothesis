/-
Adapted from L37/source437/verification/liu-cylinder/ReplayLiu.lean and
LeanChecker.replayFromImports. Copyright (c) 2023 Kim Morrison.
Authors Kim Morrison and Sebastian Ullrich, Apache-2.0.
This version discovers actual project imports, records the dependency
closure of selected declarations and checks the entire project together.
-/
import LeanChecker
open Lean

def upstream (m : Name) : Bool :=
  [`Init,`Lean,`LeanChecker,`Std,`Lake,`Mathlib,`Batteries,`Aesop,`Qq,`ProofWidgets,
    `ImportGraph,`Plausible,`LeanSearchClient,`Cli].any (·.isPrefixOf m)

def writeGraph (fresh : Std.HashMap Name ConstantInfo) (owner : Std.HashMap Name Name) : IO (Std.HashSet Name) := do
  let mut ids : Std.HashMap Name Nat := {}
  let mut names := #[]
  for (n,_) in fresh do
    ids := ids.insert n names.size
    names := names.push n
  let file ← IO.FS.Handle.mk "clients-Final/graph.tsv" .write
  let mut external : Std.HashSet Name := {}
  let mut skipped := 0
  for n in names do
    let some ci := fresh[n]? | throw <| IO.userError s!"missing declaration {n}"
    let some m := owner[n]? | throw <| IO.userError s!"missing owner {n}"
    let mut deps : Array String := #[]
    for dep in ci.getUsedConstantsAsSet do
      if let some k := ids[dep]? then deps := deps.push (toString k)
      else external := external.insert dep
    let mut signature : Array String := #[]
    for dep in ci.type.getUsedConstantsAsSet do
      if let some k := ids[dep]? then signature := signature.push (toString k)
    let types := String.intercalate "," signature.toList
    let skip := ci.isUnsafe || ci.isPartial
    if skip then skipped := skipped+1
    let edges := String.intercalate "," deps.toList
    file.putStrLn s!"{m}\t{n}\t{ci.isTheorem}\t{skip}\t{edges}\t{types}"
  file.flush
  IO.println s!"GRAPH {names.size} nodes, {skipped} partial or unsafe"
  return external

#eval (show IO Unit from do
  Lean.initSearchPath (← Lean.findSysroot)
  IO.FS.createDirAll "supported"
  let shared := System.FilePath.mk "../../L37/day19/unified20/lib"
  let localDir := System.FilePath.mk "../orb-arithmetic27/.obj"
  let swaps : Array (Name × Name) := #[(`OAI.NumberTheory.ExtendedRiemannHypothesis.Label.CenteredPrice, `OrbCentered), (`OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Sum, `OrbViewSum), (`OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Sum, `OrbLayoutSum), (`OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Sampling, `OrbSampling), (`OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorNumeric, `OrbNumeric), (`OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Scale, `OrbPriceScale), (`OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Residue, `OrbResidue), (`OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Geometry.Generate, `OrbGenerate)]
  let patchDir := System.FilePath.mk "private"
  let mut imports : Array Import := #[]
  let mut fresh : Std.HashMap Name ConstantInfo := {}
  let mut owner : Std.HashMap Name Name := {}
  let mut names := #[`RateIndex, `BridgeDigits, `BridgeOrbit, `ChannelCriterion, `ChannelOnly, `EnvelopeMinimum, `EnvelopePulse, `EnvelopeTogether, `HorizonIntervals, `HorizonSharp, `ResidualFree, `ResidualFull, `ResidualKraft, `ResidualMinimum, `ResidualPrices, `ResidualSelector, `ResidualThreshold, `SingleEqual, `SinglePrice, `WidthClassification, `WidthDip, `WidthDuration, `WidthEndpoint, `WidthGaps, `WidthSeparation, `WidthVanishing, `WingLaw]
  let clients : Array Name := #[`OrbSplit, `OrbReserve, `OrbConcrete, `BudgetSeeds, `BudgetWalk, `BudgetEnd, `BudgetLabels, `BudgetReceiver, `OrbSlope, `OrbSharper, `EnvelopeSeeds, `EnvelopePayment, `EnvelopeReceiver, `OrbPulseCap, `OrbPacking, `PulseSeeds, `PulsePayment, `PulseReceiver, `PulseScales, `PulseSample, `OrbCover, `OrbCutoff, `ScaleRange, `OrbFibre, `PulseDepth, `PulseChain, `ScaleUniform, `MovingBand, `ScaleTogether, `OrbStripMin, `OrbStripLaw, `StripShape, `StripDensity, `StripExtend, `FallingPrice, `OrbMesh, `OrbLogFee, `StripMoving, `StripSweep, `StripPlan, `StripArea, `StripInstall, `StripCeiling, `StripBound, `StripHorizon, `Goals, `OrbGrand, `GrandUse, `Family, `CylinderPlanimeter, `AggregateReceiver, `OrbCommon, `OrbAggregate, `OrbPlanimeter, `OrbCorners, `OrbRows, `OrbGram, `OrbMany, `OrbSextic, `OrbCells, `OrbLink, `LiuLayer, `LiuOneWeight, `OrbSingle, `OrbEmbedded, `OrbNormal, `OrbWeighted, `OrbSwept, `OrbPullback, `OrbIntrinsic, `OrbOwn, `OrbMixture, `OrbLipschitz, `OrbPeriod, `OrbUniform, `OrbSupport, `OrbAllBases, `OrbGap, `OrbGapSlope, `OrbGapField]
  let mut extended := false
  let mut repeats := #[]
  let mut idx := 0
  let mut privateCount := 0
  let mut privateDecls := 0
  let mut desc := #[]
  let mut links := #[]
  while h : idx < names.size do
    let m := names[idx]
    idx := idx+1
    if swaps.any (·.1 == m) then throw <| IO.userError s!"retired module {m}"
    let path ← findOLean m
    let rel := (m.toString.replace "." "/") ++ ".olean"
    let own ← (localDir / rel).pathExists
    let isNew := clients.contains m || #[`OrbFuel, `OrbMean, `OrbHull].contains m || m == `OrbCharge || swaps.any (·.2 == m)
    let expected := (if own then localDir else if isNew then patchDir else shared) / rel
    unless (← IO.FS.realPath path) == (← IO.FS.realPath expected) do
      throw <| IO.userError s!"unexpected path for {m}: {path}"
    let mut files := #[path]
    for level in [OLeanLevel.server, OLeanLevel.private] do
      let more := level.adjustFileName path
      if ← more.pathExists then files := files.push more
    let parts ← readModuleDataParts files
    if hp : parts.size = 0 then throw <| IO.userError "empty module" else
    let data := parts[parts.size-1].1
    for oldImport in parts[0].1.imports do
      let mut i := oldImport
      for (removed,added) in swaps do
        if oldImport.module == removed then
          if m == added then throw <| IO.userError s!"self import {m}"
          i := {oldImport with module := added}
      links := links.push s!"{m}\t{i.module}"
      if upstream i.module then
        unless imports.any (fun a => a.module == i.module) do imports := imports.push i
      else
        unless names.contains i.module do names := names.push i.module
    if own then
      privateCount := privateCount+1
      privateDecls := privateDecls+data.constants.size
    for n in data.constNames, ci in data.constants do
      if ci.getUsedConstantsAsSet.contains `sorryAx then throw <| IO.userError s!"placeholder in {n}"
      if let .axiomInfo _ := ci then throw <| IO.userError s!"axiom in {n}"
      if let some prev := fresh[n]? then
        let prevOwner := owner[n]!
        repeats := repeats.push s!"{prevOwner}\t{m}\t{n}\t{prev.type == ci.type}\t{prev == ci}\t{prev.isTheorem && ci.isTheorem}"
      if clients.contains m then
        if ci.isUnsafe || ci.isPartial then throw <| IO.userError s!"ineligible client {n}"
        if let some prev := fresh[n]? then
          unless prev == ci && prev.isTheorem do
            throw <| IO.userError s!"client collision {m} {n}"
          IO.println s!"IDENTICAL_HELPER {m} {n}"
          continue
      fresh := fresh.insert n ci
      owner := owner.insert n m
    if idx == names.size && !extended then
      for unit in clients do
        if names.contains unit then throw <| IO.userError s!"unexpected prior client {unit}"
        names := names.push unit
      extended := true
    desc := desc.push s!"{m}\t{own}\t{data.constants.size}"
  IO.FS.writeFile "clients-Final/modules.tsv" (String.intercalate "\n" (desc.qsort (· < ·)).toList ++ "\n")
  IO.FS.writeFile "clients-Final/imports.tsv" (String.intercalate "\n" links.toList ++ "\n")
  for (removed,added) in swaps do
    unless names.contains added && !names.contains removed do
      throw <| IO.userError s!"bad substitution {removed}"
    IO.println s!"RETIRED {removed} replaced_by {added}"
  IO.println s!"LOCAL_SCOPE {privateCount} modules, {privateDecls} declarations"
  IO.FS.writeFile "clients-Final/repeats.tsv" (String.intercalate "\n" repeats.toList ++ "\n")
  IO.println s!"REPEATED_NAMES {repeats.size}"
  let external ← writeGraph fresh owner
  let (_, state) ← importModulesCore imports |>.run
  let env ← finalizeImport state imports {} 0 false false (isModule := true)
  for m in env.header.moduleNames do
    unless upstream m do throw <| IO.userError s!"unexpected upstream import {m}"
  IO.println s!"UPSTREAM_SHARED {env.header.moduleNames.size} modules"
  let mut outside := #[]
  for n in external do
    unless (env.toKernelEnv.find? n).isSome do
      throw <| IO.userError s!"missing non-project constant {n}"
    outside := outside.push n.toString
  IO.FS.writeFile "clients-Final/external.txt" (String.intercalate "\n" (outside.qsort (· < ·)).toList ++ "\n")
  IO.println s!"UPSTREAM_CONSTANTS {outside.size} referenced directly, all present"
  let mut resident := #[]
  for (n,ci) in fresh do
    if let some base := env.toKernelEnv.find? n then
      unless ci.type == base.type do throw <| IO.userError s!"upstream type mismatch: {n}"
      resident := resident.push n.toString
  IO.FS.writeFile "clients-Final/resident.txt" (String.intercalate "\n" resident.toList ++ "\n")
  let rebuilt ← env.toKernelEnv.replay fresh
  let mut safe := 0
  let mut shared := 0
  for (n,ci) in fresh do
    if !ci.isUnsafe && !ci.isPartial then
      safe := safe+1
      if (env.toKernelEnv.find? n).isSome then shared := shared+1
      let some out := rebuilt.find? n | throw <| IO.userError s!"missing after replay: {n}"
      unless out.type == ci.type do throw <| IO.userError s!"type changed after replay: {n}"
      if (env.toKernelEnv.find? n).isNone && !(ci == out) then
        let d := out.getUsedConstantsAsSet
        let d0 := ci.getUsedConstantsAsSet
        for k in d do
          unless d0.contains k do throw <| IO.userError s!"unexpected dependency after replay {n}"
        for k in d0 do
          unless d.contains k do throw <| IO.userError s!"dependency lost after replay {n}"
  IO.println s!"KERNEL_REPLAY {names.size} modules, {safe} safe declarations, {shared} already in upstream"
  for n in #[`OrbArithmetic.ByOrbit.statement, `OrbArithmetic.ByFirst.statement,
      `OrbArithmetic.ByDigits.statement, `OrbArithmetic.Sharp.FromChannel.chebotarev,
      `OrbArithmetic.Cylinders.orbit_paid] do
    let some c := rebuilt.find? n | throw <| IO.userError s!"missing endpoint: {n}"
    unless c.isTheorem do throw <| IO.userError s!"expected theorem: {n}"
    IO.println s!"REFITTED {n}"
  let allTargets : Array Name := #[`PrimeOrb.Packing.boxes_upper, `PrimeOrb.Packing.differences_upper, `PrimeOrb.Cutoff.strict, `PrimeOrb.Fibre.necessary, `PrimeOrb.Split.last_sign, `PrimeOrb.Packing.boxes, `PrimeOrb.Packing.differences, `PrimeOrb.Pulse.least, `PrimeOrb.Pulse.room, `OrbArithmetic.Feasible.finite_iff, `OrbArithmetic.Feasible.exact_range, `OrbArithmetic.Feasible.powers, `OrbArithmetic.Channel.prefix_space, `OrbArithmetic.Channel.prefix_minimum, `OrbArithmetic.Channel.step_bound, `OrbArithmetic.Channel.Universal.total, `OrbArithmetic.Channel.Universal.prefix_range, `OrbArithmetic.ByChain.receiver, `OrbArithmetic.ByChain.no_excess, `OrbArithmetic.ByChain.statement, `OrbArithmetic.Channel.paired_labels, `OrbArithmetic.ByBudget.statement, `OrbArithmetic.ByEnvelope.simultaneous_sharp, `OrbArithmetic.ByEnvelope.statement, `OrbArithmetic.Channel.actual_loss, `OrbArithmetic.Horizon.same_iff, `OrbArithmetic.Horizon.at_digits, `OrbArithmetic.ByPulse.frozen, `OrbArithmetic.ByPulse.realized, `OrbArithmetic.ByPulse.simultaneous, `OrbArithmetic.ByPulse.no_excess, `OrbArithmetic.ByPulse.statement, `OrbArithmetic.Feasible.adm, `OrbArithmetic.Feasible.transfer, `OrbArithmetic.Feasible.standard_band, `OrbArithmetic.Feasible.all_parameters, `OrbArithmetic.Feasible.uniform, `OrbArithmetic.Feasible.away, `OrbArithmetic.Moving.shrink, `OrbArithmetic.Moving.Strong.excess, `OrbArithmetic.Moving.large, `OrbArithmetic.Moving.no_uniform_cutoff, `OrbArithmetic.Moving.coexist, `PrimeOrb.Strips.Optimization.tangent, `PrimeOrb.Strips.Optimization.floor, `PrimeOrb.Strips.release, `PrimeOrb.Strips.strip_exact, `PrimeOrb.Strips.fee_picked, `PrimeOrb.Strips.fee_le, `OrbArithmetic.Rungs.lower, `OrbArithmetic.Rungs.lift, `OrbArithmetic.Rungs.lower_to_backs, `OrbArithmetic.Rungs.Held.extend, `OrbArithmetic.Rungs.earn, `OrbArithmetic.Rungs.core_primes, `OrbArithmetic.Rungs.available, `OrbArithmetic.Rungs.choose, `OrbArithmetic.Rungs.step, `OrbArithmetic.Rungs.extend, `OrbArithmetic.Level.restrict_gain, `OrbArithmetic.Level.moving, `PrimeOrb.Mesh.approach, `PrimeOrb.Mesh.finite, `PrimeOrb.Mesh.bound, `PrimeOrb.Strips.Sweep.reserve_pos, `PrimeOrb.Strips.Sweep.step, `PrimeOrb.Strips.Sweep.width, `PrimeOrb.Strips.Sweep.charge, `OrbArithmetic.Rungs.window_later, `OrbArithmetic.Rungs.layers, `OrbArithmetic.Rungs.one_batch, `OrbArithmetic.Rungs.sweepStep, `OrbArithmetic.Rungs.sweep, `OrbArithmetic.Rungs.Plan.extend, `OrbArithmetic.Rungs.supply, `OrbArithmetic.Rungs.assemble, `OrbArithmetic.Rungs.can_shrink, `OrbArithmetic.Rungs.cap, `OrbArithmetic.Rungs.bill, `OrbArithmetic.Rungs.space, `OrbArithmetic.Rungs.region, `OrbArithmetic.Rungs.Actual.excess, `OrbArithmetic.Rungs.moving_digits, `OrbArithmetic.Rungs.test_region, `OrbArithmetic.Rungs.measured, `OrbArithmetic.Rungs.varying, `OrbArithmetic.Rungs.swept, `GrandRH.onLine_prod_iff, `GrandRH.zeta_iff, `GrandRH.DirichletRH.riemann, `GrandRH.dirichlet_iff_primitive, `GrandRH.continuation_iff, `GrandRH.HolomorphicRH.delta, `GrandRH.delta_iff_classical, `GrandRH.deltaTower_iff, `GrandRH.Standard.right_iff, `GrandRH.cuspidal_iff, `GrandRH.CuspidalRH.specialize, `PrimeOrb.Grand.of_statement, `PrimeOrb.Grand.supported, `MovingFamily.pairing, `MovingFamily.fixed_count, `MovingFamily.relations, `MovingFamily.products, `MovingFamily.family, `MovingFamily.no_fixed, `MovingFamily.order_detected, `MovingFamily.ordered_invariant, `MovingFamily.triangle, `MovingFamily.frame, `MovingFamily.scores, `PrimeHorn.Planimeter.radial_edge, `PrimeHorn.Planimeter.normalized_jump, `PrimeHorn.Planimeter.split_entry, `PrimeHorn.Planimeter.split_exit, `PrimeHorn.Planimeter.edge_linear, `PrimeHorn.Planimeter.closedArea_linear, `PrimeHorn.Planimeter.phase_AB_area, `PrimeHorn.Planimeter.phase_BC_area, `PrimeHorn.Planimeter.phase_CA_area, `PrimeHorn.Planimeter.cube_probe_area, `PrimeHorn.Planimeter.square_probe_area, `PrimeHorn.Planimeter.reflected_area, `PrimeHorn.Planimeter.signed_cell_integral, `PrimeHorn.Planimeter.superposed_edge, `PrimeHorn.Planimeter.superposed_closed_area, `AggregateReceiver.aggregate_excess, `AggregateReceiver.zero_free_of_aggregate, `OrbArithmetic.Common.common_point, `OrbArithmetic.Common.length_grows, `OrbArithmetic.Common.logarithmic, `OrbArithmetic.Common.at_base, `OrbArithmetic.Common.read_blend, `OrbArithmetic.Common.Dip.mix, `OrbArithmetic.Common.Dip.average, `OrbArithmetic.Common.via_dip, `OrbArithmetic.Common.fixed, `OrbArithmetic.Common.supported, `OrbArithmetic.Common.apply_receiver, `PrimeOrb.Orientation.orthogonal, `PrimeOrb.Orientation.oriented, `PrimeOrb.Orientation.frobenius, `PrimeOrb.Orientation.defect, `PrimeOrb.Orientation.unit_defect, `PrimeOrb.Orientation.reverse, `PrimeOrb.Orientation.witness, `PrimeOrb.Orientation.closed, `PrimeOrb.Orientation.cube_closed, `PrimeOrb.Corners.missing, `PrimeOrb.Corners.eight, `PrimeOrb.Corners.equality, `PrimeOrb.ClassRows.frame_action, `PrimeOrb.ClassRows.trace, `PrimeOrb.ClassRows.frame_turn, `PrimeOrb.ClassRows.table, `PrimeOrb.ClassRows.powers, `PrimeOrb.ClassRows.stochastic, `PrimeOrb.ClassRows.standard, `PrimeOrb.ClassRows.determinant, `PrimeOrb.ClassRows.off_diagonal, `PrimeOrb.ClassRows.tame, `PrimeOrb.ClassRows.changing_weights, `PrimeOrb.Window.sv_sign, `PrimeOrb.Window.first_sv, `PrimeOrb.Window.three_terms, `OrbArithmetic.Common.selected_volume, `OrbArithmetic.Common.selected, `OrbArithmetic.Common.selected_average, `OrbArithmetic.Common.swept_family, `OrbArithmetic.Common.swept_aggregate, `PrimeOrb.Sextic.comm23, `PrimeOrb.Sextic.count, `PrimeOrb.Sextic.mean23, `PrimeOrb.Sextic.signed, `PrimeOrb.Sextic.average, `PrimeOrb.Sextic.combine, `PrimeOrb.Sextic.displayed, `PrimeOrb.Sextic.matrix, `PrimeOrb.Cylinder.telescope, `PrimeOrb.Cylinder.coefficient, `PrimeOrb.Cylinder.compression, `PrimeOrb.Cylinder.factor_ne, `PrimeOrb.Cylinder.recover_mellin, `PrimeOrb.Sextic.pair, `PrimeOrb.Sextic.one_class, `PrimeOrb.Sextic.one_cap, `PrimeOrb.Sextic.from_cylinder, `FieldTarget.LiuLayer.smooth_of_band, `FieldTarget.LiuLayer.vanish, `FieldTarget.LiuLayer.rational, `FieldTarget.LiuLayer.lift, `FieldTarget.LiuLayer.conclusion, `FieldTarget.LiuOneWeight.split_formula, `FieldTarget.LiuOneWeight.analytic, `FieldTarget.LiuOneWeight.detect, `FieldTarget.LiuOneWeight.field, `FieldTarget.LiuOneWeight.conclusion, `PrimeOrb.Single.dense, `PrimeOrb.Single.to_band, `PrimeOrb.Single.zero, `PrimeOrb.Single.rounded, `PrimeOrb.Embedded.coefficient_pos, `PrimeOrb.Embedded.mass_one, `PrimeOrb.Embedded.analytic, `PrimeOrb.Embedded.sign, `PrimeOrb.Embedded.detect, `PrimeOrb.Embedded.field, `PrimeOrb.Embedded.one, `PrimeOrb.Embedded.two, `PrimeOrb.Embedded.single_field, `PrimeOrb.Embedded.pair_field, `PrimeOrb.Embedded.conclusion, `PrimeOrb.Embedded.quiet, `PrimeOrb.Embedded.served, `PrimeOrb.Embedded.every_subfield, `PrimeOrb.Embedded.paid, `PrimeOrb.Embedded.rational_pair, `PrimeOrb.Embedded.statement, `PrimeOrb.Embedded.grand, `OrbArithmetic.Common.swept_point, `OrbArithmetic.Common.swept_tests, `OrbArithmetic.Common.swept_statement, `PrimeOrb.Pullback.lower, `PrimeOrb.Pullback.escape, `PrimeOrb.Pullback.rescale, `PrimeOrb.Pullback.normalized, `PrimeOrb.Pullback.same_old, `PrimeOrb.Pullback.old_at, `PrimeOrb.Pullback.old_all, `PrimeOrb.Pullback.through_original, `PrimeOrb.Intrinsic.degree_one, `PrimeOrb.Intrinsic.cofinite, `PrimeOrb.Intrinsic.identity, `PrimeOrb.Intrinsic.analytic, `PrimeOrb.Intrinsic.receive, `PrimeOrb.Intrinsic.same, `PrimeOrb.Intrinsic.at_digit, `PrimeOrb.Intrinsic.all_weights, `PrimeOrb.Intrinsic.smooth, `PrimeOrb.Intrinsic.all_fields, `PrimeOrb.Intrinsic.statement, `PrimeOrb.Mixture.regular, `PrimeOrb.Mixture.convex, `PrimeOrb.Mixture.boundary, `PrimeOrb.Mixture.visible, `PrimeOrb.Mixture.blind, `PrimeOrb.Mixture.irrational_detect, `PrimeOrb.Mixture.row_values, `PrimeOrb.Mixture.compare, `PrimeOrb.LipschitzTest.abel, `PrimeOrb.LipschitzTest.error, `PrimeOrb.LipschitzTest.make, `PrimeOrb.LipschitzTest.Test.shift, `PrimeOrb.LipschitzTest.Test.mass, `PrimeOrb.LipschitzTest.room, `PrimeOrb.LipschitzTest.uniform, `PrimeOrb.LipschitzTest.inside, `PrimeOrb.LipschitzTest.past, `PrimeOrb.LipschitzTest.finite, `PrimeOrb.LipschitzTest.single, `PrimeOrb.LipschitzTest.convex, `PrimeOrb.LipschitzTest.allowance, `PrimeOrb.LipschitzTest.transported, `PrimeOrb.LipschitzTest.direct, `PrimeOrb.LipschitzTest.all_bases, `PrimeOrb.LipschitzTest.two, `PrimeOrb.LipschitzTest.field, `PrimeOrb.Separation.height, `PrimeOrb.Separation.high, `PrimeOrb.Separation.low, `PrimeOrb.Separation.simultaneous, `PrimeOrb.Separation.linear, `PrimeOrb.Separation.each, `PrimeOrb.Separation.every_power, `PrimeOrb.Separation.original, `PrimeOrb.Separation.intrinsic, `PrimeOrb.Separation.average23, `PrimeOrb.Separation.same_sextic]
  for n in allTargets do
    let some c := rebuilt.find? n | throw <| IO.userError s!"missing new target {n}"
    unless c.isTheorem && clients.contains owner[n]! do
      throw <| IO.userError s!"bad client owner {n}"
    IO.println s!"CLIENT {n}"
  env.freeRegions)
