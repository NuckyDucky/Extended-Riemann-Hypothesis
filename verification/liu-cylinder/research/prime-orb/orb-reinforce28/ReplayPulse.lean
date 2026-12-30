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
  let file ← IO.FS.Handle.mk "clients-Pulse/graph.tsv" .write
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
  let swaps : Array (Name × Name) := #[(`OAI.NumberTheory.ExtendedRiemannHypothesis.Label.CenteredPrice, `OrbCentered), (`OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Sum, `OrbViewSum), (`OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Sum, `OrbLayoutSum), (`OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Sampling, `OrbSampling), (`OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorNumeric, `OrbNumeric)]
  let patchDir := System.FilePath.mk "private"
  let mut imports : Array Import := #[]
  let mut fresh : Std.HashMap Name ConstantInfo := {}
  let mut owner : Std.HashMap Name Name := {}
  let mut names := #[`RateIndex, `BridgeDigits, `BridgeOrbit, `ChannelCriterion, `ChannelOnly, `EnvelopeMinimum, `EnvelopePulse, `EnvelopeTogether, `HorizonIntervals, `HorizonSharp, `ResidualFree, `ResidualFull, `ResidualKraft, `ResidualMinimum, `ResidualPrices, `ResidualSelector, `ResidualThreshold, `SingleEqual, `SinglePrice, `WidthClassification, `WidthDip, `WidthDuration, `WidthEndpoint, `WidthGaps, `WidthSeparation, `WidthVanishing, `WingLaw]
  let clients : Array Name := #[`OrbSplit, `OrbReserve, `OrbConcrete, `BudgetSeeds, `BudgetWalk, `BudgetEnd, `BudgetLabels, `BudgetReceiver, `OrbSlope, `OrbSharper, `EnvelopeSeeds, `EnvelopePayment, `EnvelopeReceiver, `OrbPulseCap, `OrbPacking, `PulseSeeds, `PulsePayment, `PulseReceiver, `PulseScales, `PulseSample, `OrbCover, `OrbCutoff, `ScaleRange, `OrbFibre, `PulseDepth, `PulseChain]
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
    let isNew := clients.contains m || #[`OrbFuel].contains m || m == `OrbCharge || swaps.any (·.2 == m)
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
  IO.FS.writeFile "clients-Pulse/modules.tsv" (String.intercalate "\n" (desc.qsort (· < ·)).toList ++ "\n")
  IO.FS.writeFile "clients-Pulse/imports.tsv" (String.intercalate "\n" links.toList ++ "\n")
  for (removed,added) in swaps do
    unless names.contains added && !names.contains removed do
      throw <| IO.userError s!"bad substitution {removed}"
    IO.println s!"RETIRED {removed} replaced_by {added}"
  IO.println s!"LOCAL_SCOPE {privateCount} modules, {privateDecls} declarations"
  IO.FS.writeFile "clients-Pulse/repeats.tsv" (String.intercalate "\n" repeats.toList ++ "\n")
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
  IO.FS.writeFile "clients-Pulse/external.txt" (String.intercalate "\n" (outside.qsort (· < ·)).toList ++ "\n")
  IO.println s!"UPSTREAM_CONSTANTS {outside.size} referenced directly, all present"
  let mut resident := #[]
  for (n,ci) in fresh do
    if let some base := env.toKernelEnv.find? n then
      unless ci.type == base.type do throw <| IO.userError s!"upstream type mismatch: {n}"
      resident := resident.push n.toString
  IO.FS.writeFile "clients-Pulse/resident.txt" (String.intercalate "\n" resident.toList ++ "\n")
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
  let allTargets : Array Name := #[`PrimeOrb.Packing.boxes_upper, `PrimeOrb.Packing.differences_upper, `PrimeOrb.Cutoff.strict, `PrimeOrb.Fibre.necessary, `PrimeOrb.Split.last_sign, `PrimeOrb.Packing.boxes, `PrimeOrb.Packing.differences, `PrimeOrb.Pulse.least, `PrimeOrb.Pulse.room, `OrbArithmetic.Feasible.finite_iff, `OrbArithmetic.Feasible.exact_range, `OrbArithmetic.Feasible.powers, `OrbArithmetic.Channel.prefix_space, `OrbArithmetic.Channel.prefix_minimum, `OrbArithmetic.Channel.step_bound, `OrbArithmetic.Channel.Universal.total, `OrbArithmetic.Channel.Universal.prefix_range, `OrbArithmetic.ByChain.receiver, `OrbArithmetic.ByChain.no_excess, `OrbArithmetic.ByChain.statement, `OrbArithmetic.Channel.paired_labels, `OrbArithmetic.ByBudget.statement, `OrbArithmetic.ByEnvelope.simultaneous_sharp, `OrbArithmetic.ByEnvelope.statement, `OrbArithmetic.Channel.actual_loss, `OrbArithmetic.Horizon.same_iff, `OrbArithmetic.Horizon.at_digits, `OrbArithmetic.ByPulse.frozen, `OrbArithmetic.ByPulse.realized, `OrbArithmetic.ByPulse.simultaneous, `OrbArithmetic.ByPulse.no_excess, `OrbArithmetic.ByPulse.statement]
  for n in allTargets do
    let some c := rebuilt.find? n | throw <| IO.userError s!"missing new target {n}"
    unless c.isTheorem && clients.contains owner[n]! do
      throw <| IO.userError s!"bad client owner {n}"
    IO.println s!"CLIENT {n}"
  env.freeRegions)
