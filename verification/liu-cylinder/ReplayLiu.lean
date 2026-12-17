/-
Batch version of LeanChecker.replayFromImports from Lean 4.35.0,
Copyright (c) 2023 Kim Morrison, Apache-2.0, authors Kim Morrison and Sebastian Ullrich.
Import just the shared upstream dependencies, then replay all new constants together.
-/
import LeanChecker
open Lean

#eval (show IO Unit from do
  let some input ← IO.getEnv "LIU_MODULES" | throw <| IO.userError "expected LIU_MODULES"
  let some dir ← IO.getEnv "LIU_BUILD" | throw <| IO.userError "expected LIU_BUILD"
  let names := (input.splitOn ",").map String.toName
  Lean.initSearchPath (← Lean.findSysroot)
  let mut imports : Array Import := #[]
  let mut fresh : Std.HashMap Name ConstantInfo := {}
  let mut publicTheorems : Array String := #[]
  for m in names do
    let path ← findOLean m
    let expected := System.FilePath.mk dir / ((m.toString.replace "." "/") ++ ".olean")
    unless (← IO.FS.realPath path) == (← IO.FS.realPath expected) do
      throw <| IO.userError s!"unexpected path for {m}: {path}"
    let mut files := #[path]
    for level in [OLeanLevel.server, OLeanLevel.private] do
      let more := level.adjustFileName path
      if ← more.pathExists then files := files.push more
    let parts ← readModuleDataParts files
    if h : parts.size = 0 then throw <| IO.userError "empty module" else
    let data := parts[parts.size-1].1
    for i in parts[0].1.imports do
      unless names.contains i.module || imports.any (fun a => a.module == i.module) do
        imports := imports.push i
    for n in data.constNames, ci in data.constants do
      if ci.getUsedConstantsAsSet.contains `sorryAx then throw <| IO.userError s!"placeholder in {n}"
      if let .axiomInfo _ := ci then throw <| IO.userError s!"axiom in {n}"
      if let .thmInfo _ := ci then
        unless n.isInternalOrNum do
          publicTheorems := publicTheorems.push n.toString
      fresh := fresh.insert n ci
    IO.println s!"prepared {m} ({data.constants.size} declarations)"
  let (_, state) ← importModulesCore imports |>.run
  let env ← finalizeImport state imports {} 0 false false (isModule := true)
  for m in names do
    if env.header.moduleNames.contains m then throw <| IO.userError s!"already imported {m}"
  for m in env.header.moduleNames ++ names.toArray do
    if [`OAI, `OpenAI].any (fun p => p.isPrefixOf m) then
      throw <| IO.userError s!"excluded import {m}"
  if let some audit ← IO.getEnv "LIU_AUDIT" then
    let modules := (env.header.moduleNames ++ names.toArray).map (·.toString)
    IO.FS.writeFile (System.FilePath.mk audit / "modules.txt") (String.intercalate "\n" modules.toList)
    IO.FS.writeFile (System.FilePath.mk audit / "theorems.txt")
      (String.intercalate "\n" publicTheorems.toList)
    IO.println s!"IMPORT_AUDIT {modules.size} modules, {publicTheorems.size} public theorems"
  discard <| env.toKernelEnv.replay fresh
  IO.println s!"KERNEL_REPLAY {names.length} modules, {fresh.size} declarations"
  env.freeRegions)
