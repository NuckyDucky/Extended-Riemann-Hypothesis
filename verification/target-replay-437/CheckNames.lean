import LeanChecker
open Lean

/- An aggregate kernel replay indexes constants by name. Check every repeated
   entry before relying on that index. Replay each owner of a differing theorem
   individually with its own imports. -/
private def checkNames : IO (Array Name) := do
  let names := ((← IO.FS.readFile "names.txt").splitOn ",").map String.toName
  let objects := (← IO.FS.readFile "objects.txt").splitOn "\n"
  unless names.length == objects.length do throw <| IO.userError "wrong object count"
  let mut seen : Std.HashMap Name (Name × ConstantInfo) := {}
  let mut repeated := 0
  let mut owners : Array Name := #[]
  for m in names, obj in objects do
    let path ← findOLean m
    unless (← IO.FS.realPath path) == (← IO.FS.realPath (.mk obj)) do
      throw <| IO.userError s!"unexpected path for {m}"
    let mut files := #[path]
    for level in [OLeanLevel.server, OLeanLevel.private] do
      let more := level.adjustFileName path
      if ← more.pathExists then files := files.push more
    let parts ← readModuleDataParts files
    if h : parts.size = 0 then throw <| IO.userError "empty module" else
    let data := parts[parts.size-1].1
    unless data.constNames.size == data.constants.size do
      throw <| IO.userError s!"declaration count differs in {m}"
    for n in data.constNames, ci in data.constants do
      if let some (owner, old) := seen[n]? then
        repeated := repeated + 1
        if old != ci then
          unless old.levelParams == ci.levelParams && old.type == ci.type do
            throw <| IO.userError s!"different signatures for {n} in {owner} and {m}"
          match old, ci with
          | .thmInfo _, .thmInfo _ =>
            IO.println s!"ALTERNATE {n} {owner} {m}"
            for origin in #[owner, m] do
              unless owners.contains origin do owners := owners.push origin
          | _, _ => throw <| IO.userError s!"conflicting declarations for {n}"
      else
        seen := seen.insert n (m, ci)
  IO.println s!"NAME_AGREEMENT {seen.size} {repeated} {owners.size}"
  return owners

#eval (show IO Unit from do
  Lean.initSearchPath (← Lean.findSysroot)
  let owners ← checkNames
  if (← IO.getEnv "REPLAY_PROOF_OWNERS") == some "1" then
    for m in owners do
      replayFromImports m
      IO.println s!"REPLAYED {m}")
