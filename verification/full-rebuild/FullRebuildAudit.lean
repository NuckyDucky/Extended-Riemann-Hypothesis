import Lean

/-!
An audit of every declaration owned by the supplied source module inventory.
The generated caller is a legacy file, so the pinned compiler imports private
proof bodies. This code traverses both types and values, including inductive
constructors and recursor reductions. It does not admit mathematical claims.
-/

open Lean Elab Command

namespace FullRebuildAudit

def allowedAxioms : Array Name := #[`propext, `Classical.choice, `Quot.sound]

def owner (env : Environment) (name : Name) : Name :=
  match env.getModuleIdxFor? name with
  | some index => env.header.moduleNames[index.toNat]?.getD env.mainModule
  | none => env.mainModule

def dependencies (info : ConstantInfo) : Array Name := Id.run do
  let mut result := info.type.getUsedConstants
  if let some value := info.value? (allowOpaque := true) then
    result := result ++ value.getUsedConstants
  match info with
  | .inductInfo value => result := result ++ value.ctors.toArray
  | .recInfo value =>
    for rule in value.rules do
      result := (result.push rule.ctor) ++ rule.rhs.getUsedConstants
  | _ => pure ()
  return result

def namesJson (names : Array Name) : Json :=
  toJson (names.map Name.toString)

def run (output : String) : CommandElabM Unit := do
  let env := (← getEnv).setExporting false
  if env.header.isModule then
    throwError "The full rebuild auditor requires a legacy caller with private proof bodies."
  for imp in env.header.modules do
    unless imp.importAll do
      throwError "Private proof bodies were not loaded for {imp.module}."
  let some rootsFile ← liftIO <| IO.getEnv "ERH_ROOT_MODULES_FILE"
    | throwError "Missing exact root module inventory."
  let rootsText ← liftIO <| IO.FS.readFile ⟨rootsFile⟩
  let rootModules := (rootsText.splitOn "\n").filterMap fun line =>
    if line.isEmpty then none else some line.toName
  if rootModules.isEmpty then throwError "Empty root module inventory."
  let rootModuleSet : NameSet := NameSet.ofList rootModules
  for moduleName in rootModules do
    unless env.header.moduleNames.contains moduleName do
      throwError "Audited source module {moduleName} was not imported."
  let mut rootDeclarations : Array Name := #[]
  for (name, _) in env.constants.toList do
    if rootModuleSet.contains (owner env name) then
      rootDeclarations := rootDeclarations.push name
  let mut queue := rootDeclarations
  let mut seen : NameSet := {}
  let mut index := 0
  let mut axioms : NameSet := {}
  let mut edges : Nat := 0
  let mut theoremCount : Nat := 0
  while index < queue.size do
    let name := queue[index]!
    index := index + 1
    if !seen.contains name then
      seen := seen.insert name
      let some info := env.checked.get.find? name
        | throwError "Missing checked dependency {name}; refusing a partial audit."
      if info.isTheorem then
        theoremCount := theoremCount + 1
        if (info.value? (allowOpaque := true)).isNone then
          throwError "Missing proof body for {name}."
      if info.isAxiom then axioms := axioms.insert name
      let next := dependencies info
      edges := edges + next.size
      queue := queue ++ next
  let actual := axioms.toArray.qsort Name.lt
  let extra := actual.filter fun name => !allowedAxioms.contains name
  let report := Json.mkObj [
    ("schema", toJson "erh-full-source-declaration-audit-v1"),
    ("accepted", toJson extra.isEmpty),
    ("allTransitivePrivateBodiesLoaded", toJson true),
    ("rootModules", namesJson rootModules.toArray),
    ("rootDeclarations", namesJson (rootDeclarations.qsort Name.lt)),
    ("reachableDeclarations", toJson seen.size),
    ("reachableTheorems", toJson theoremCount),
    ("traversedEdges", toJson edges),
    ("allowedAxioms", namesJson allowedAxioms),
    ("actualAxioms", namesJson actual),
    ("additionalAxioms", namesJson extra)
  ]
  liftIO <| IO.FS.writeFile ⟨output⟩ (report.pretty ++ "\n")
  unless extra.isEmpty do
    throwError "Additional axioms found in the full registered source closure: {extra}."
  logInfo m!"FULL_REBUILD_AXIOM_AUDIT_PASS roots={rootModules.length} declarations={seen.size}"

elab "#full_rebuild_audit" output:str : command => run output.getString

end FullRebuildAudit
