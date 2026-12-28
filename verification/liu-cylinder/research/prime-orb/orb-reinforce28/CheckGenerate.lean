/-
Exact type compatibility of the price replacement. The historical module
is read only as data, never installed in the comparison kernel.
Replay technique from ReplayRate.lean, adapted from LeanChecker.replayFromImports.
Copyright (c) 2023 Kim Morrison. Authors Kim Morrison and Sebastian Ullrich.
Apache-2.0.
-/
import LeanChecker
open Lean

def objectsAt (path : System.FilePath) : IO (Array Import × Array ConstantInfo) := do
  let mut files := #[path]
  for level in [OLeanLevel.server,OLeanLevel.private] do
    let f := level.adjustFileName path
    if ← f.pathExists then files := files.push f
  let parts ← readModuleDataParts files
  if h : parts.size = 0 then throw <| IO.userError "missing module" else
  pure (parts[0].1.imports,parts[parts.size-1].1.constants)

#eval (show IO Unit from do
  Lean.initSearchPath (← Lean.findSysroot)
  let removed := `OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Geometry.Generate
  let (_,old) ← objectsAt (← findOLean removed)
  let (imports,fresh) ← objectsAt (← findOLean `OrbGenerate)
  let mut supply : Std.HashMap Name ConstantInfo := {}
  for ci in fresh do
    if ci.isUnsafe || ci.isPartial || ci.getUsedConstantsAsSet.contains `sorryAx then
      throw <| IO.userError s!"ineligible {ci.name}"
    if let .axiomInfo _ := ci then throw <| IO.userError s!"axiom {ci.name}"
    supply := supply.insert ci.name ci
  for i in imports do
    IO.println s!"DIRECT_IMPORT {i.module}"
    unless #[`Init, `OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Geometry.Base, `OrbHull].contains i.module do
      throw <| IO.userError s!"unexpected imported module: {i.module}"
  let (_,state) ← importModulesCore imports |>.run
  let env ← finalizeImport state imports {} 0 false false (isModule := true)
  if env.header.moduleNames.contains removed then throw <| IO.userError "retired module in imports"
  for m in #[`OAI.NumberTheory.ExtendedRiemannHypothesis.Label.CenteredPrice, `OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Sum, `OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Sum, `OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Sampling, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorNumeric, `OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Scale, `OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Residue, `OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Geometry.Generate] do
    if env.header.moduleNames.contains m then throw <| IO.userError s!"excluded import {m}"
    IO.println s!"EXCLUDED_IMPORT {m}"
  let mut expected : Std.HashSet String := {}
  for line in ← IO.FS.lines "removed/Generate/withdrawn.tsv" do
    let [_,k,_,_] := line.splitOn "\t" | throw <| IO.userError "bad ledger row"
    if k != "name" && !k.startsWith "_private." then expected := expected.insert k
  let mut n := 0
  let mut changed := 0
  let mut identical := 0
  for ci in old do
    if !ci.name.toString.startsWith "_private." then
      if (env.toKernelEnv.find? ci.name).isSome then throw <| IO.userError s!"already present {ci.name}"
      let some next := supply[ci.name]? | throw <| IO.userError s!"missing interface {ci.name}"
      unless next.isTheorem && ci.isTheorem && ci.type == next.type && ci.levelParams == next.levelParams do
        throw <| IO.userError s!"signature mismatch {ci.name}"
      let some oldBody := ci.value? true | throw <| IO.userError "missing old proof"
      let some newBody := next.value? true | throw <| IO.userError "missing new proof"
      if expected.contains ci.name.toString then
        if oldBody == newBody then identical := identical+1 else changed := changed+1
        IO.println s!"MATCH_INTERFACE {ci.name} body_equal={oldBody == newBody}"
        n := n+1
      else
        IO.println s!"DUPLICATE_HELPER {ci.name} body_equal={oldBody == newBody}"
  unless n == expected.size do throw <| IO.userError "incomplete public coverage"
  let rebuilt ← env.toKernelEnv.replay supply
  for (k,ci) in supply do
    let some checked := rebuilt.find? k | throw <| IO.userError s!"missing replacement after replay {k}"
    unless checked.type == ci.type do throw <| IO.userError s!"type drift {k}"
  IO.println s!"INTERFACES {n} DIFFERENT_TERM {changed} IDENTICAL_TERM {identical}"
  IO.println s!"REPLAYED {supply.size} UNAVAILABLE {removed}"
  env.freeRegions)
