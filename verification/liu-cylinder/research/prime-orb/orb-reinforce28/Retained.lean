/-
Retain original compiled terms after cutting all external project declarations.
Adapted from ReplayRate.lean and LeanChecker.replayFromImports.
Copyright (c) 2023 Kim Morrison. Authors Kim Morrison and Sebastian Ullrich.
Apache-2.0. The input objects are data files, never imports of the new kernel.
-/
import LeanChecker
open Lean

def upstream (m : Name) : Bool :=
  [`Init,`Lean,`LeanChecker,`Std,`Lake,`Mathlib,`Batteries,`Aesop,`Qq,`ProofWidgets,
    `ImportGraph,`Plausible,`LeanSearchClient,`Cli].any (·.isPrefixOf m)

def requests (mode : String) : IO (Std.HashMap String String) := do
  let mut out := {}
  for line in ← IO.FS.lines s!"removed/indices/{mode}.tsv" do
    let [_,m,n] := line.splitOn "\t" | throw <| IO.userError s!"bad manifest line {line}"
    out := Std.HashMap.insert out n m
  return out

def checkSubset (mode : String) (kernel : Kernel.Environment)
    (terms : Std.HashMap Name ConstantInfo) : IO Unit := do
  for (n,ci) in terms do
    if (kernel.find? n).isSome then throw <| IO.userError s!"unexpected resident {n}"
    for k in ci.getUsedConstantsAsSet do
      unless terms.contains k || (kernel.find? k).isSome do
        throw <| IO.userError s!"{mode} missing {k} for {n}"
  let rebuilt ← kernel.replay terms
  for (n,ci) in terms do
    let some out := rebuilt.find? n | throw <| IO.userError s!"missing after replay {n}"
    unless out.type == ci.type do throw <| IO.userError s!"type changed {n}"
  IO.println s!"RETAINED {mode} {terms.size} kernel-checked with zero project imports"

#eval (show IO Unit from do
  Lean.initSearchPath (← Lean.findSysroot)
  let mut imports : Array Import := #[]
  let mut seen : Std.HashSet Name := {}
  for line in ← IO.FS.lines "supported/imports.tsv" do
    let [_,m] := line.splitOn "\t" | throw <| IO.userError "bad import list"
    let mod := m.toName
    if upstream mod && !seen.contains mod then
      imports := imports.push {module := mod}
      seen := seen.insert mod
  let (_,state) ← importModulesCore imports |>.run
  let env ← finalizeImport state imports {} 0 false false (isModule := true)
  for m in env.header.moduleNames do
    unless upstream m do throw <| IO.userError s!"project module imported {m}"
  IO.println s!"UPSTREAM_ONLY {env.header.moduleNames.size}"
  let requested ← requests "local"
  let strict ← requests "quarantine"
  let mut modules : Std.HashSet String := {}
  for (_,m) in requested do modules := modules.insert m
  let mut good : Std.HashMap Name ConstantInfo := {}
  let mut deep : Std.HashMap Name ConstantInfo := {}
  for m in modules do
    if m.contains "." || m.contains "/" || m.contains "\\" then throw <| IO.userError s!"nonlocal module {m}"
    let path := System.FilePath.mk ("../orb-arithmetic27/.obj/" ++ m ++ ".olean")
    let mut files := #[path]
    for level in [OLeanLevel.server,OLeanLevel.private] do
      let more := level.adjustFileName path
      if ← more.pathExists then files := files.push more
    let parts ← readModuleDataParts files
    if hp : parts.size = 0 then throw <| IO.userError s!"no module {m}" else
    let data := parts[parts.size-1].1
    for n in data.constNames, ci in data.constants do
      if requested[n.toString]? == some m then
        if ci.isUnsafe || ci.isPartial || ci.getUsedConstantsAsSet.contains `sorryAx then
          throw <| IO.userError s!"ineligible {n}"
        if let .axiomInfo _ := ci then throw <| IO.userError s!"axiom {n}"
        good := good.insert n ci
        if strict[n.toString]? == some m then deep := deep.insert n ci
  unless good.size == requested.size && deep.size == strict.size do
    throw <| IO.userError "missing terms from owned objects"
  IO.println s!"ORIGINAL_TERM_MODULES {modules.size}"
  checkSubset "quarantine" env.toKernelEnv deep
  checkSubset "local" env.toKernelEnv good
  for n in #[`OrbArithmetic.Channel.price,`OrbArithmetic.ByDigits.slots_iff,
      `OrbArithmetic.Cylinders.formula,`OrbArithmetic.Cylinders.identifies,
      `OrbArithmetic.Single.biggest,`OrbArithmetic.Selector.bound] do
    unless good.contains n do throw <| IO.userError s!"expected survivor {n}"
    IO.println s!"ORIGINAL {n}"
  env.freeRegions)
