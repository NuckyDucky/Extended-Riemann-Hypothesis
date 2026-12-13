import Lean

open Lean

/-- Audit imported kernel declarations, including theorem values and opaque bodies. -/
def traceDependencies (root : Name) (index : Nat) : CoreM Unit := do
  let env ← getEnv
  let kernel := env.checked.get
  let some (.thmInfo _) := kernel.find? root | throwError "Missing theorem {root}"
  let expected ← collectAxioms root
  let file ← IO.FS.Handle.mk s!"closure-{index}.ndjson" .write
  file.putStrLn (toJson (expected.map toString)).compress
  let mut queue := #[root]
  let mut seen : Std.HashSet Name := {root}
  let mut pos := 0
  let mut chunk := ""
  while pos < queue.size do
    let n := queue[pos]!
    let some ci := kernel.find? n | throwError "Unresolved kernel constant {n}"
    let some idx := env.getModuleIdxFor? n | throwError "No module for {n}"
    let mod := env.header.moduleNames[idx.toNat]!
    let kind := match ci with
      | .axiomInfo _ => "axiom"
      | .thmInfo _ => "theorem"
      | _ => if ci.isUnsafe then "unsafe" else if ci.isPartial then "partial" else ""

    for d in ci.getUsedConstantsAsSet do
      unless seen.contains d do
        seen := seen.insert d
        queue := queue.push d

    chunk := chunk ++ (toJson #[n.toString, mod.toString, kind, toString queue.size]).compress ++ "\n"
    pos := pos + 1
    if pos % 1024 == 0 then
      file.putStr chunk
      chunk := ""
  file.putStr chunk
  file.flush
  IO.println s!"TRACE {root} {pos}"

set_option maxHeartbeats 0 in
#eval show CoreM Unit from do
  let some raw ← IO.getEnv "AUDIT_NAMES" | throwError "Missing AUDIT_NAMES"
  let mut idx := 0
  for target in raw.splitOn "," do
    traceDependencies target.toName idx
    idx := idx + 1
