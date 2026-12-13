import Lean
import Lean.Replay

open Lean
namespace Fresh

def log (msg : String) : IO Unit := do
  IO.println msg
  (← IO.getStdout).flush

def checkSafe (ci : ConstantInfo) : IO Unit := do
  if ci.isUnsafe || ci.isPartial then throw <| IO.userError s!"unsafe or partial: {ci.name}"
  if let .axiomInfo _ := ci then
    unless [`propext, `Classical.choice, `Quot.sound].contains ci.name do
      throw <| IO.userError s!"unapproved axiom: {ci.name}"

def run (src : Environment) (root : Name) : IO Unit := do
  let k := src.toKernelEnv
  let some (.thmInfo original) := k.find? root | throw <| IO.userError "expected theorem"
  let mut selected : Std.HashMap Name ConstantInfo := {}
  let mut queue := #[root]
  let mut seen : Std.HashSet Name := {root}
  let mut pos := 0
  let mut extras : Array Name := #[]
  let file ← IO.FS.Handle.mk "fresh_closure.ndjson" .write
  let mut chunk := ""
  while pos < queue.size do
    let n := queue[pos]!
    let some ci := k.find? n | throw <| IO.userError s!"missing {n}"
    checkSafe ci
    selected := selected.insert n ci
    let some idx := src.getModuleIdxFor? n | throw <| IO.userError s!"no module {n}"
    let mod := src.header.moduleNames[idx.toNat]!
    for d in ci.getUsedConstantsAsSet do
      unless seen.contains d do
        queue := queue.push d
        seen := seen.insert d
    -- Inductive groups are indivisible. Quotient creation also needs Eq.
    let group := match ci with
      | .inductInfo i => i.all
      | .ctorInfo i => [i.induct]
      | .quotInfo _ => [`Eq, `Quot]
      | _ => []
    for d in group do
      unless seen.contains d do
        extras := extras.push d
        queue := queue.push d
        seen := seen.insert d
    chunk := chunk ++ (toJson #[n.toString, mod.toString]).compress ++ "\n"
    pos := pos + 1
    if pos % 1024 == 0 then
      file.putStr chunk
      chunk := ""
  file.putStr chunk
  file.flush
  log s!"CLOSURE {selected.size} GROUP_ENQUEUES {extras.size}"
  -- See LeanChecker.checkExport. Quot generates the other three constants atomically.
  let inputs := [`Quot.ind, `Quot.lift, `Quot.mk].foldl (init := selected) (·.erase ·)
  let blank := (← mkEmptyEnvironment 0).toKernelEnv
  for (n, _) in blank.constants do throw <| IO.userError s!"nonempty initial kernel: {n}"
  log s!"REPLAY {inputs.size} TRUST 0"
  let checked ← blank.replay inputs
  log "REPLAY_DONE"
  for (n, before) in selected do
    let some after := checked.find? n | throw <| IO.userError s!"not replayed {n}"
    unless before == after do throw <| IO.userError s!"different constant {n}"
  let mut total := 0
  for (n, ci) in checked.constants do
    checkSafe ci
    if let .axiomInfo _ := ci then log s!"AXIOM {n}"
    unless selected.contains n do
      match ci with
      | .quotInfo _ | .recInfo _ =>
        unless k.find? n == some ci do throw <| IO.userError s!"generated mismatch {n}"
      | _ => throw <| IO.userError s!"unexpected declaration {n}"
    total := total + 1
  let some (.thmInfo finalThm) := checked.find? root | throw <| IO.userError "missing theorem"
  unless original.levelParams == finalThm.levelParams && original.type == finalThm.type &&
         original.value == finalThm.value do throw <| IO.userError "theorem changed"
  log s!"FINAL {total} ROOT {root} TYPE {finalThm.type} BODY_EQUAL"

end Fresh

unsafe def main (args : List String) : IO Unit := do
  let [mod, root] := args | throw <| IO.userError "module and theorem required"
  initSearchPath (← findSysroot)
  Lean.withImportModules #[{module := mod.toName}] {} fun src =>
    Fresh.run src root.toName
