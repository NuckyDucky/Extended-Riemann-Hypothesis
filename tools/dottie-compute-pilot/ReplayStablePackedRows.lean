import LeanChecker

open Lean

/- Load the common imports once. Each module's own declarations go through a
   fresh kernel replay against the same imported environment. -/
private def moduleData (name : Name) (path : System.FilePath) : IO (Array (ModuleData × CompactedRegion)) := do
  let actual ← IO.FS.realPath (← findOLean name)
  let expected ← IO.FS.realPath path
  unless actual == expected do
    throw <| IO.userError s!"{name} resolved to {actual}, expected {expected}"
  let parts := #[actual, OLeanLevel.server.adjustFileName actual, OLeanLevel.private.adjustFileName actual]
  readModuleDataParts (← parts.filterM (·.pathExists))

#eval (show IO Unit from do
  let some manifest ← IO.getEnv "ERH_SHARED_REPLAY_MANIFEST"
    | throw <| IO.userError "expected ERH_SHARED_REPLAY_MANIFEST"
  let targets := (← IO.FS.readFile ⟨manifest⟩).splitOn "\n"
  initSearchPath (← findSysroot)
  let mut importsAndEnv : Option (Array Import × Environment) := none
  let mut seen : Std.HashSet Name := {}
  for line in targets do
    if !line.isEmpty then
      let [moduleText, path] := line.splitOn "\t"
        | throw <| IO.userError "expected a module name and an object path"
      let name := moduleText.toName
      if name.isAnonymous || seen.contains name then
        throw <| IO.userError s!"empty or duplicate module name {moduleText}"
      let parts ← moduleData name ⟨path⟩
      let some (first, _) := parts[0]?
        | throw <| IO.userError s!"no object data for {name}"
      let some (last, _) := parts.back?
        | throw <| IO.userError s!"no object data for {name}"
      let env ← match importsAndEnv with
        | none =>
          let (_, state) ← (importModulesCore first.imports).run
          let base ← finalizeImport state first.imports {} 0 false false (isModule := true)
          importsAndEnv := some (first.imports, base)
          pure base
        | some (imports, base) =>
          unless imports == first.imports do
            throw <| IO.userError s!"{name} differs from the common import list"
          pure base
      let mut declarations := {}
      for constName in last.constNames, info in last.constants do
        declarations := declarations.insert constName info
      discard <| env.toKernelEnv.replay declarations
      seen := seen.insert name
      IO.println s!"KERNEL_REPLAY {name}"
  let some (_, env) := importsAndEnv
    | throw <| IO.userError "expected at least one module"
  env.freeRegions)
