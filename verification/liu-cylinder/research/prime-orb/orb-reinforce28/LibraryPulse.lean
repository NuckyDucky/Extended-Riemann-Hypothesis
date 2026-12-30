import LeanChecker
open Lean

def decodeSeed (line : String) : Except String Name := do
  let row ← (← Json.parse line).getArr?
  let want ← row[0]!.getStr?
  let xs ← row[1]!.getArr?
  let mut n := Name.anonymous
  for x in xs.reverse do
    match x with
    | .str s => n := n.str s
    | _ => n := n.num (← x.getNat?)
  unless n.toString == want do throw "invalid name"
  return n

#eval (show IO Unit from do
  Lean.initSearchPath (← Lean.findSysroot)
  let blob ← IO.FS.readFile "walk-Pulse/upstream.json"
  let imports : Array Import ← IO.ofExcept <| (Json.parse blob).bind fromJson?
  let (_,state) ← importModulesCore imports |>.run
  let env ← finalizeImport state imports {} 0 false false (isModule := true)
  let K := env.toKernelEnv
  IO.println s!"UPSTREAM_SHARED {env.header.moduleNames.size} modules"
  let permissible := #[`propext,`Classical.choice,`Quot.sound]
  let mut work := #[]
  for line in ← IO.FS.lines "walk-Pulse/seeds.jsonl" do
    work := work.push (← IO.ofExcept <| decodeSeed line)
  let checkpoints ← IO.FS.Handle.mk "walk-Pulse/external-progress.txt" .write
  checkpoints.putStrLn s!"SEEDS {work.size}"
  checkpoints.flush
  let mut completed : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  while let some n := work.back? do
    work := work.pop
    if completed.contains n then continue
    completed := completed.insert n
    if completed.size % 5000 == 0 then
      checkpoints.putStrLn s!"CHECKED {completed.size} PENDING {work.size}"
      checkpoints.flush
    let some ci := K.find? n | throw <| IO.userError s!"missing external dependency {n}"
    if ci.isUnsafe || ci.isPartial || n == `sorryAx then
      throw <| IO.userError s!"unsafe or admitted dependency {n}"
    if let .axiomInfo _ := ci then
      unless permissible.contains n do throw <| IO.userError s!"extra axiom {n}"
      axioms := axioms.insert n
    for dep in ci.getUsedConstantsAsSet do
      unless completed.contains dep do work := work.push dep
  for ax in axioms do IO.println s!"ALLOWED_AXIOM {ax}"
  IO.FS.withFile "walk-Pulse/outside.txt" .write fun f => do
    for n in completed do f.putStrLn n.toString
  IO.println s!"EXTERNAL_UNION {completed.size} MISSING 0 REJECTED 0"
  env.freeRegions)
