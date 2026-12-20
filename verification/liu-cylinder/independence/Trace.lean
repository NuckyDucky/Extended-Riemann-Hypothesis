import Lean

/-!
Read the private proof data. Follow types and bodies all the way into the
upstream libraries. Write edges so a reader can retrace a particular path.
This checks dependencies. Kernel replay is performed separately.
-/
open Lean
namespace DependencyTrace

def kind : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .thmInfo _ => "theorem"
  | .defnInfo _ => "definition"
  | .opaqueInfo _ => "opaque"
  | _ => "kernel"

partial def visit (env : Environment) (output : IO.FS.Handle)
    (n : Name) : StateT NameSet IO Unit := do
  if (← get).contains n then return
  modify (·.insert n)
  let some ci := env.find? n | throw <| IO.userError s!"missing declaration {n}"
  let some idx := env.getModuleIdxFor? n | throw <| IO.userError s!"no module for {n}"
  let modName := env.header.moduleNames[idx.toNat]!
  let deps := ci.getUsedConstantsAsSet.toList
  let row := [modName.toString, n.toString, kind ci] ++ deps.map (·.toString)
  output.putStrLn (toJson row).compress
  for dep in deps do visit env output dep

#eval (show IO Unit from do
  Lean.initSearchPath (← Lean.findSysroot)
  let modules := ((← IO.FS.readFile "imports.txt").splitOn "\n").filter (· != "")
  let names := ((← IO.FS.readFile "claims.txt").splitOn "\n").filter (· != "")
  let imports := modules.toArray.map fun m => ({module := m.toName} : Import)
  let env ← importModules imports {} (level := .private)
  IO.FS.writeFile "modules.txt" (String.intercalate "\n" (env.header.moduleNames.toList.map Name.toString))
  IO.FS.withFile "graph.jsonl" .write fun output => do
    let mut seen : NameSet := {}
    for root in names do
      let some (.thmInfo _) := env.find? root.toName |
        throw <| IO.userError s!"expected theorem {root}"
      let (_, s) ← (visit env output root.toName).run seen
      seen := s
      IO.println s!"traced {root}"
  env.freeRegions)
end DependencyTrace
