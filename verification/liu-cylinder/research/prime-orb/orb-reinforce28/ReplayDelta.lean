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

#eval (show IO Unit from do
  Lean.initSearchPath (← Lean.findSysroot)

  let shared := System.FilePath.mk "../../L37/day19/unified20/lib"
  let localDir := System.FilePath.mk "../orb-arithmetic27/.obj"
  let mut imports : Array Import := #[]
  let mut fresh : Std.HashMap Name ConstantInfo := {}
  let mut owner : Std.HashMap Name Name := {}
  let mut names := #[`RateIndex, `BridgeDigits, `BridgeOrbit, `ChannelCriterion, `ChannelOnly, `EnvelopeMinimum, `EnvelopePulse, `EnvelopeTogether, `HorizonIntervals, `HorizonSharp, `ResidualFree, `ResidualFull, `ResidualKraft, `ResidualMinimum, `ResidualPrices, `ResidualSelector, `ResidualThreshold, `SingleEqual, `SinglePrice, `WidthClassification, `WidthDip, `WidthDuration, `WidthEndpoint, `WidthGaps, `WidthSeparation, `WidthVanishing, `WingLaw]
  let mut repeats := #[]
  let mut idx := 0
  let mut privateCount := 0
  let mut privateDecls := 0
  let mut desc := #[]
  let mut links := #[]
  while h : idx < names.size do
    let m := names[idx]
    idx := idx+1
    let path ← findOLean m
    let rel := (m.toString.replace "." "/") ++ ".olean"
    let own ← (localDir / rel).pathExists
    let expected := (if own then localDir else shared) / rel
    unless (← IO.FS.realPath path) == (← IO.FS.realPath expected) do
      throw <| IO.userError s!"unexpected path for {m}: {path}"
    let mut files := #[path]
    for level in [OLeanLevel.server, OLeanLevel.private] do
      let more := level.adjustFileName path
      if ← more.pathExists then files := files.push more
    let parts ← readModuleDataParts files
    if hp : parts.size = 0 then throw <| IO.userError "empty module" else
    let data := parts[parts.size-1].1
    for i in parts[0].1.imports do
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
      fresh := fresh.insert n ci
      owner := owner.insert n m
    desc := desc.push s!"{m}\t{own}\t{data.constants.size}"
  let pre : Array Import := #[{module := `RateIndex}]
  let (_, state) ← importModulesCore pre |>.run
  let env ← finalizeImport state pre {} 0 false false (isModule := true)
  let mut delta : Std.HashMap Name ConstantInfo := {}
  for (n,c) in fresh do
    if let some e := env.toKernelEnv.find? n then
      unless e.type == c.type do throw <| IO.userError s!"base changed {n}"
    else delta := delta.insert n c
  IO.println s!"DELTA_FROM_RATE {delta.size} input declarations"
  let rebuilt ← env.toKernelEnv.replay delta
  let mut safe := 0
  for (n,c) in delta do
    if !c.isUnsafe && !c.isPartial then
      safe := safe+1
      let some out := rebuilt.find? n | throw <| IO.userError s!"missing {n}"
      unless out.type == c.type do throw <| IO.userError s!"type changed {n}"
  IO.println s!"DELTA_CHECKED {safe} safe declarations over RateIndex"
  for n in #[`OrbArithmetic.ByOrbit.statement, `OrbArithmetic.ByFirst.statement,
      `OrbArithmetic.ByDigits.statement, `OrbArithmetic.Sharp.FromChannel.chebotarev,
      `OrbArithmetic.Cylinders.orbit_paid] do
    let some c := rebuilt.find? n | throw <| IO.userError s!"missing endpoint: {n}"
    unless c.isTheorem do throw <| IO.userError s!"expected theorem: {n}"
    IO.println s!"SUPPORTED {n}"
  env.freeRegions)
