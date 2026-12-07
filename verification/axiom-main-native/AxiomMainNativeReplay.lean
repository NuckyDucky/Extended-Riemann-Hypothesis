import Lean.Elab.Command
import Lean.Replay
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts
import Lean.Util.InstantiateLevelParams
import Lean.Util.ReplaceExpr
import LeanExport.Parse

/-! Kernel replay of only the exact AxiomMath quantitative and public Main proofs. -/

open Lean

namespace AxiomMainNative

private def outer : Name := `DedekindZetaZeroFree.dedekindZeta_ne_zero
private def quantitative : Name := `DedekindZetaZeroFree.Quantitative.dedekindZeta_ne_zero
private def statement : Name := `AxiomDedekindStableChallenge.statement
private def standard : NameSet := .ofList [`propext, `Classical.choice, `Quot.sound]

private def rename (moved : NameSet) (name : Name) : Name :=
  if moved.contains name then `AxiomMainArchived ++ name else name

private partial def changeExpr (moved : NameSet) (expr : Expr) : Expr :=
  expr.replace fun e => match e with
    | .const n levels => if moved.contains n then some (.const (rename moved n) levels) else none
    | .proj n i value =>
      if moved.contains n then some (.proj (rename moved n) i (changeExpr moved value)) else none
    | _ => none

private def relocate (moved : NameSet) (info : ConstantInfo) : ConstantInfo :=
  let rn := rename moved
  let re := changeExpr moved
  let common := {info.toConstantVal with name := rn info.name, type := re info.type}
  match info with
  | .defnInfo v => .defnInfo {v with toConstantVal := common, value := re v.value, all := v.all.map rn}
  | .thmInfo v => .thmInfo {v with toConstantVal := common, value := re v.value, all := v.all.map rn}
  | .opaqueInfo v => .opaqueInfo {v with toConstantVal := common, value := re v.value, all := v.all.map rn}
  | .inductInfo v => .inductInfo {v with toConstantVal := common, all := v.all.map rn, ctors := v.ctors.map rn}
  | .ctorInfo v => .ctorInfo {v with toConstantVal := common, induct := rn v.induct}
  | .recInfo v => .recInfo {v with
      toConstantVal := common
      all := v.all.map rn
      rules := v.rules.map fun r => {r with ctor := rn r.ctor, rhs := re r.rhs}}
  | .axiomInfo v => .axiomInfo {v with toConstantVal := common}
  | .quotInfo v => .quotInfo {v with toConstantVal := common}

private def sameExpr (env : Environment) (old native : ConstantInfo) (a b : Expr) : Bool :=
  old.levelParams.length == native.levelParams.length &&
    (a == b || (a.getUsedConstants.all fun n => (env.find? n).isSome) &&
      Kernel.isDefEqGuarded env {}
        (a.instantiateLevelParams old.levelParams (native.levelParams.map Level.param)) b)

private def compatible (env : Environment) (old native : ConstantInfo) : Bool :=
  !old.isUnsafe && !old.isPartial && !native.isUnsafe && !native.isPartial &&
  sameExpr env old native old.type native.type &&
  match old, native with
  | .defnInfo a, .defnInfo b => sameExpr env old native a.value b.value
  | .thmInfo _, .thmInfo _ => true
  | .axiomInfo a, .axiomInfo b => standard.contains a.name && a.name == b.name
  | .quotInfo a, .quotInfo b => a.kind == b.kind
  | .opaqueInfo a, .opaqueInfo b => sameExpr env old native a.value b.value
  | .inductInfo a, .inductInfo b =>
    a.ctors == b.ctors && a.all == b.all && a.numParams == b.numParams && a.numIndices == b.numIndices &&
      a.numNested == b.numNested && a.isRec == b.isRec
  | .ctorInfo a, .ctorInfo b =>
    a.induct == b.induct && a.cidx == b.cidx && a.numFields == b.numFields && a.numParams == b.numParams
  | .recInfo a, .recInfo b =>
    a.all == b.all && a.numParams == b.numParams && a.numIndices == b.numIndices &&
      a.numMotives == b.numMotives && a.numMinors == b.numMinors && a.k == b.k &&
      a.rules.length == b.rules.length &&
      (a.rules.zip b.rules).all fun (r, s) =>
        r.ctor == s.ctor && r.nfields == s.nfields && sameExpr env old native r.rhs s.rhs
  | _, _ => false

private abbrev Constants := Std.HashMap Name ConstantInfo
private abbrev Recursors := Std.HashMap Name (Array Name)

private def recursorsFor (archive : Constants) : Recursors := Id.run do
  let mut output : Recursors := {}
  for (name, info) in archive do
    if let .recInfo val := info then
      for parent in val.all do
        output := output.alter parent fun prior => some ((prior.getD #[]).push name)
  return output

private def family (archive : Constants) (recursors : Recursors) (info : ConstantInfo) : Array Name := Id.run do
  let parents := match info with
    | .inductInfo val => val.all
    | .ctorInfo val => [val.induct]
    | .recInfo val => val.all
    | _ => []
  let mut result := #[]
  for n in parents do
    if let some (ConstantInfo.inductInfo val) := archive[n]? then
      for parent in val.all do
        if let some (ConstantInfo.inductInfo peer) := archive[parent]? then
          result := result ++ #[parent] ++ peer.ctors.toArray ++ recursors[parent]?.getD #[]
  return result

private def signatureDeps (info : ConstantInfo) : Array Name :=
  info.type.getUsedConstants ++ match info with
  | .defnInfo val => val.value.getUsedConstants
  | .opaqueInfo val => val.value.getUsedConstants
  | .inductInfo val => val.all.toArray ++ val.ctors.toArray
  | .ctorInfo val => #[val.induct]
  | .recInfo val => val.all.toArray ++ val.rules.toArray.flatMap (fun rule => #[rule.ctor] ++ rule.rhs.getUsedConstants)
  | _ => #[]

private def canonicalOwner (env : Environment) (name : Name) : Bool :=
  match env.getModuleIdxFor? name with
  | none => false
  | some owner =>
    let moduleName := env.allImportedModuleNames[owner.toNat]!
    moduleName == `Batteries.Classes.RatCast ||
      [`Mathlib, `Init, `Lean, `Std].any (·.isPrefixOf moduleName)

-- Reusing the inductive name alone does not preserve the field types at projection indices.
private def compatibleConstructors (env : Environment) (archive : Constants)
    (familyNames : Array Name) : Bool :=
  familyNames.all fun name =>
    match archive[name]? with
    | some (ConstantInfo.ctorInfo old) =>
      match env.find? name with
      | some (ConstantInfo.ctorInfo native) =>
        canonicalOwner env name && compatible env (.ctorInfo old) (.ctorInfo native)
      | _ => false
    | _ => true

-- A reused structure must also agree with the transported types of its fields.
private def movesConstructorDependency (archive : Constants) (familyNames : Array Name)
    (moved : NameSet) : Bool :=
  familyNames.any fun name =>
    match archive[name]? with
    | some (ConstantInfo.ctorInfo ctor) => ctor.type.getUsedConstants.any moved.contains
    | _ => false

private def closurePass (env : Environment) (archive : Constants) (recursors : Recursors)
    (targets : Array Name) (forced : NameSet) (memo : Std.HashMap Name Bool) :
    IO (Constants × NameSet × Std.HashMap Name Bool) := do
  let mut todo := targets
  let mut i := 0
  let mut moved := forced
  let mut seen : NameSet := {}
  let mut selected : Constants := {}
  let mut cache := memo
  while i < todo.size do
    let n := todo[i]!
    i := i + 1
    if seen.contains n then continue
    seen := seen.insert n
    let some info := archive[n]? | throw (IO.userError s!"Missing proof dependency: {n}")
    if info.isUnsafe || info.isPartial then throw (IO.userError s!"Unsafe or partial proof dependency {n}")
    let familyNames := family archive recursors info
    let signature := signatureDeps info
    if !moved.contains n && !signature.any moved.contains && !familyNames.any moved.contains &&
        !movesConstructorDependency archive familyNames moved then
      let ownShape ← match cache[n]? with
        | some result => pure result
        | none =>
          let result := match env.find? n with
            | some native =>
              canonicalOwner env n && compatible env info native &&
                (match info with
                 | .inductInfo _ => compatibleConstructors env archive familyNames
                 | _ => true)
            | none => false
          cache := cache.insert n result
          pure result
      if ownShape then
        -- The stable kernel environment already supplies this declaration and its dependencies.
        -- Inspect their signatures so a relocated dependency can propagate.
        todo := todo ++ signature
        continue
    if let .axiomInfo _ := info then throw (IO.userError s!"The proof delta cannot introduce an axiom: {n}")
    if let .quotInfo _ := info then throw (IO.userError s!"The proof delta cannot relocate a quotient primitive: {n}")
    moved := moved.insert n
    for member in familyNames do moved := moved.insert member
    selected := selected.insert n info
    todo := todo ++ signature ++ familyNames
    if let some value := info.value? (allowOpaque := true) then
      todo := todo ++ value.getUsedConstants
  return (selected, moved, cache)

private partial def closedDelta (env : Environment) (archive : Constants) (recursors : Recursors)
    (targets : Array Name) (forced : NameSet) (memo : Std.HashMap Name Bool)
    (pass : Nat := 1) : IO (Constants × NameSet) := do
  let (selected, moved, cache) ← closurePass env archive recursors targets forced memo
  IO.println s!"AXIOM_MAIN_CLOSURE pass={pass} selected={selected.size} relocated={moved.size}"
  if moved.size == forced.size then return (selected, moved)
  closedDelta env archive recursors targets moved cache (pass + 1)

private def nativeEnvironment : IO Environment := do
  initSearchPath (← findSysroot)
  importModules #[{module := `AxiomDedekindStableChallenge},
    {module := `Mathlib.Analysis.CStarAlgebra.Classes}] {}

private def checkAxioms (env : Environment) (name : Name) : IO Unit := do
  let (axs, _) ← (Lean.collectAxioms name : CoreM (Array Name)).toIO
    {fileName := "AxiomMainNativeReplay", fileMap := default} {env}
  unless axs.size == 3 && axs.all standard.contains do
    throw (IO.userError s!"The exact Main proof axioms differ: {axs}")
  IO.println s!"AXIOM_MAIN_AXIOMS {name} {axs}"


/- The candidate is a separately named, quarantined module. It never inhabits
the accepted provider path merely because its renamed declarations replay. -/
private def candidateModule : Name := `AxiomDedekindTransportedCandidate

private def writeJson (path : System.FilePath) (value : Json) : IO Unit :=
  IO.FS.writeFile path (value.pretty ++ "\n")

private def readJson (path : System.FilePath) : IO Json := do
  match Json.parse (← IO.FS.readFile path) with
  | .ok value => pure value
  | .error message => throw (IO.userError s!"Invalid diagnostic JSON at {path}: {message}")

private def expressionReport (env : Environment) (expr : Expr) : IO Json := do
  let options := (({} : Options).setBool `pp.all true).setBool `pp.universes true
  let (printed, _, _) ←
    (do pure (← Meta.ppExpr expr).pretty : MetaM String).toIO
      {fileName := "AxiomMainNativeDiagnostics", fileMap := default, options} {env}
  pure <| Json.mkObj [
    ("pretty", toJson printed),
    ("rawExpr", toJson (reprStr expr)),
    ("constants", toJson (expr.getUsedConstants.map Name.toString))]

private def declarationReport (info : ConstantInfo) : Json :=
  Json.mkObj [
    ("name", toJson info.name.toString),
    ("levelParameters", toJson (info.levelParams.map Name.toString)),
    ("typeExpr", toJson (reprStr info.type)),
    ("constructors", match info with
      | .inductInfo value => toJson (value.ctors.map Name.toString)
      | _ => Json.null),
    ("constructorParent", match info with
      | .ctorInfo value => toJson value.induct.toString
      | _ => Json.null),
    ("recursorRules", match info with
      | .recInfo value => Json.arr (value.rules.toArray.map fun rule => Json.mkObj [
          ("constructor", toJson rule.ctor.toString),
          ("fields", toJson rule.nfields),
          ("rhsExpr", toJson (reprStr rule.rhs))])
      | _ => Json.null),
    ("valueExpr", match info.value? (allowOpaque := true) with
      | some value => toJson (reprStr value)
      | none => Json.null)]

private def expectedStatement (env : Environment) : IO Expr := do
  let some info := env.find? statement
    | throw (IO.userError s!"Missing exact native statement: {statement}")
  let some value := info.value? (allowOpaque := true)
    | throw (IO.userError s!"The exact native statement has no definition body: {statement}")
  pure value

/-- Save the mapping and original statement while the authentic archive is
still present. Resuming diagnosis does not need to parse that archive again. -/
private def saveDiagnosticInput (archive : Constants) (recursors : Recursors) (env : Environment)
    (selected : Constants) (moved : NameSet) (directory : System.FilePath) : IO Unit := do
  IO.FS.createDirAll directory
  IO.FS.withFile (directory / "relocations.ndjson") .write fun handle => do
    for (name, _) in selected do
      handle.putStrLn <| (Json.mkObj [
        ("original", toJson name.toString),
        ("transported", toJson (rename moved name).toString)]).compress
  let mut roots : Array Json := #[]
  let mut signatureDeclarations : Array Json := #[]
  let mut seen : NameSet := {}
  for root in #[quantitative, outer] do
    let some info := archive[root]?
      | throw (IO.userError s!"Missing original diagnostic root: {root}")
    let movedSignature := info.type.getUsedConstants.filter moved.contains
    roots := roots.push <| Json.mkObj [
      ("originalName", toJson root.toString),
      ("transportedName", toJson (rename moved root).toString),
      ("originalType", ← expressionReport env info.type),
      ("renamedTypeExpr", toJson (reprStr (changeExpr moved info.type))),
      ("movedSignatureConstants", toJson (movedSignature.map Name.toString))]
    let mut related := movedSignature
    for name in movedSignature do
      if let some info := archive[name]? then
        related := related ++ family archive recursors info
    for name in related do
      if seen.contains name then continue
      seen := seen.insert name
      let some archived := archive[name]?
        | throw (IO.userError s!"Missing moved signature declaration: {name}")
      let native := env.find? name
      signatureDeclarations := signatureDeclarations.push <| Json.mkObj [
        ("name", toJson name.toString),
        ("directSignatureReference", toJson (movedSignature.contains name)),
        ("wasRelocated", toJson (moved.contains name)),
        ("archived", declarationReport archived),
        ("renamed", declarationReport (relocate moved archived)),
        ("native", match native with
          | some info => declarationReport info
          | none => Json.null),
        ("compatibleBeforeRelocation", toJson (native.any (compatible env archived))),
        ("movedDirectDependencies",
          toJson (((signatureDeps archived).filter moved.contains).map Name.toString))]
  writeJson (directory / "original-statement.json") <| Json.mkObj [
    ("schemaVersion", toJson (1 : Nat)),
    ("accepted", toJson false),
    ("source", toJson "authenticated original export; before namespace relocation"),
    ("expectedStatementName", toJson statement.toString),
    ("expectedExpanded", ← expressionReport env (← expectedStatement env)),
    ("roots", Json.arr roots),
    ("movedSignatureDeclarations", Json.arr signatureDeclarations)]

private def exactMatchReport (env : Environment) (type : Expr) : IO (Bool × Json) := do
  match Kernel.isDefEq env {} type (mkConst statement) with
  | .ok isExact => pure (isExact, Json.mkObj [
      ("status", toJson (if isExact then "match" else "mismatch")),
      ("matches", toJson isExact)])
  | .error error => pure (false, Json.mkObj [
      ("status", toJson "kernel-comparison-error"),
      ("matches", toJson false),
      ("error", toJson (← (error.toMessageData {}).toString))])

/-- Diagnostic evidence only. Even an exact match here does not issue an
accepted transport or provider receipt. -/
private def saveStatementDiagnostics (env : Environment)
    (originalInput : Json) (directory : System.FilePath) (phase : String) : IO Unit := do
  IO.FS.createDirAll directory
  let mut targets : Array Json := #[]
  let mut allMatch := true
  for originalName in #[quantitative, outer] do
    let targetName := `AxiomMainArchived ++ originalName
    let some (.thmInfo info) := env.find? targetName
      | throw (IO.userError s!"Missing quarantined theorem: {targetName}")
    let (isExact, comparison) ← exactMatchReport env info.type
    allMatch := allMatch && isExact
    targets := targets.push <| Json.mkObj [
      ("originalName", toJson originalName.toString),
      ("transportedName", toJson targetName.toString),
      ("transportedType", ← expressionReport env info.type),
      ("expectedStatementName", toJson statement.toString),
      ("expectedExpanded", ← expressionReport env (← expectedStatement env)),
      ("kernelExactComparison", comparison)]
  writeJson (directory / "statement-diagnostics.json") <| Json.mkObj [
    ("schemaVersion", toJson (1 : Nat)),
    ("accepted", toJson false),
    ("phase", toJson phase),
    ("candidateModule", toJson candidateModule.toString),
    ("exactTargetChecked", toJson true),
    ("exactTargetMatches", toJson allMatch),
    ("originalEvidence", originalInput),
    ("targets", Json.arr targets)]
  IO.println s!"AXIOM_MAIN_DIAGNOSTIC_EXACT_TARGET matches={allMatch} accepted=false"

private def requireExactStatement (env : Environment) (type : Expr) (target : Name)
    (label : String) : IO Unit := do
  match Kernel.isDefEq env {} type (mkConst target) with
  | .ok true => pure ()
  | .ok false => throw (IO.userError s!"{label}: exact stable statement differs: {target}")
  | .error error =>
    throw (IO.userError s!"{label}: {← (error.toMessageData {}).toString}")

private def verifyRenamedIdentity (archive : Constants) (checked : Environment)
    (moved : NameSet) (originalName : Name) : IO TheoremVal := do
  let some (.thmInfo original) := archive[originalName]?
    | throw (IO.userError s!"Missing actual original theorem {originalName}")
  unless original.levelParams.isEmpty do throw (IO.userError s!"Unexpected theorem level parameters: {originalName}")
  let targetName := rename moved originalName
  let some (.thmInfo transported) := checked.find? targetName
    | throw (IO.userError s!"The stable kernel did not issue the transported theorem: {originalName}")
  unless transported.value == changeExpr moved original.value && transported.type == changeExpr moved original.type do
    throw (IO.userError s!"The accepted theorem differs from the original renamed proof term or type: {originalName}")
  pure transported

private def verifyTheorem (archive : Constants) (checked : Environment) (moved : NameSet)
    (originalName statement : Name) : IO Unit := do
  let transported ← verifyRenamedIdentity archive checked moved originalName
  let targetName := rename moved originalName
  requireExactStatement checked transported.type statement s!"Transported theorem {targetName}"
  checkAxioms checked targetName
  IO.println s!"AXIOM_MAIN_EXACT_TYPE {targetName} {statement}"

private def checkOriginalType (original : TheoremVal) (env : Environment) : IO Unit := do
  unless original.levelParams.isEmpty && original.value.getUsedConstants.contains quantitative do
    throw (IO.userError "The original Main wrapper does not apply the exact quantitative theorem")
  let missing := original.type.getUsedConstants.filter fun name => (env.find? name).isNone
  unless missing.isEmpty do
    throw (IO.userError s!"Missing native theorem-signature inputs: {missing}")
  requireExactStatement env original.type statement "Original theorem signature"
  IO.println s!"AXIOM_MAIN_ORIGINAL_NATIVE_TYPE {outer} {statement}"

private def checkInterface (archive : Constants) (env : Environment) : IO Unit := do
  let some (.thmInfo original) := archive[outer]?
    | throw (IO.userError "Missing actual original Main theorem")
  let some (.thmInfo quantitativeProof) := archive[quantitative]?
    | throw (IO.userError "Missing actual original quantitative theorem")
  unless original.type == quantitativeProof.type && quantitativeProof.levelParams.isEmpty do
    throw (IO.userError "The original Main and quantitative theorem signatures differ")
  checkOriginalType original env

private def checkSignatureCapsule (path : System.FilePath) : IO Unit := do
  let capsule ← IO.FS.withFile path .read fun handle =>
    LeanExport.parseStream (IO.FS.Stream.ofHandle handle)
  let some (.thmInfo original) := capsule.constMap[outer]?
    | throw (IO.userError "The authenticated signature capsule has no original Main theorem")
  unless capsule.constOrder == #[outer] do
    throw (IO.userError "The signature capsule has unexpected declarations")
  checkOriginalType original (← nativeEnvironment)

private def replayProof (archive : Constants) (env : Environment)
    (target diagnostics : System.FilePath) : IO Unit := do
  let some publicProof := archive[outer]? | throw (IO.userError "Missing original public Main proof")
  let some quantitativeProof := archive[quantitative]?
    | throw (IO.userError "Missing original quantitative Main proof")
  let roots : Constants := (({} : Constants).insert outer publicProof).insert quantitative quantitativeProof
  let recursors := recursorsFor archive
  let (selected, moved) ← closedDelta env archive recursors
    #[outer] (.ofList [outer, quantitative]) {}
  saveDiagnosticInput archive recursors env selected moved diagnostics
  let mut renamed : Constants := {}
  for (originalName, originalInfo) in selected do
    if (`HeckeSevenEighths).isPrefixOf originalName then
      throw (IO.userError s!"Unexpected dependency on a Hu declaration: {originalName}")
    let info := relocate moved originalInfo
    unless (env.find? info.name).isNone && !renamed.contains info.name do
      throw (IO.userError s!"Native or renamed proof declaration collision: {info.name}")
    renamed := renamed.insert info.name info
  let checkedKernel ← env.toKernelEnv.replay renamed
  let checked := Environment.ofKernelEnv checkedKernel
  for name in [quantitative, outer] do
    let _ ← verifyRenamedIdentity roots checked moved name
  let constants := checkedKernel.constants.map₂.toList.toArray.map Prod.snd
  for name in [quantitative, outer] do
    unless constants.any (·.name == rename moved name) do
      throw (IO.userError s!"The stable module payload is missing the replayed theorem {name}.")
  -- Preserve the expensive checked state before testing its external native
  -- interface. This separate module is explicitly unaccepted.
  let candidate := diagnostics / "AxiomDedekindTransportedCandidate.olean"
  saveModuleData candidate candidateModule {
    isModule := false, imports := env.header.imports, constNames := constants.map (·.name),
    constants, extraConstNames := #[], entries := #[]}
  writeJson (diagnostics / "candidate-checkpoint.json") <| Json.mkObj [
    ("schemaVersion", toJson (1 : Nat)),
    ("accepted", toJson false),
    ("scope", toJson "quarantined renamed proof; not a native AxiomMath provider"),
    ("candidateModule", toJson candidateModule.toString),
    ("candidateFile", toJson candidate.toString),
    ("sourceIdentityChecksPassed", toJson true),
    ("kernelReplayCompleted", toJson true),
    ("independentReplayCompleted", toJson false),
    ("exactTargetChecked", toJson false),
    ("expectedStatementName", toJson statement.toString),
    ("selectedDeclarations", toJson selected.size),
    ("relocatedDeclarations", toJson moved.size),
    ("savedDeclarations", toJson constants.size)]
  IO.println s!"AXIOM_MAIN_QUARANTINED_CANDIDATE {candidateModule} accepted=false"
  let originalInput ← readJson (diagnostics / "original-statement.json")
  saveStatementDiagnostics checked originalInput diagnostics "initial-transport"
  -- These acceptance checks are unchanged. A candidate never substitutes for
  -- the exact target or for the independent replay required by the shell gate.
  for name in [quantitative, outer] do
    verifyTheorem roots checked moved name statement
  saveModuleData target `AxiomDedekindTransportedProof {
    isModule := false, imports := env.header.imports, constNames := constants.map (·.name),
    constants, extraConstNames := #[], entries := #[]}
  for name in [quantitative, outer] do
    IO.println s!"AXIOM_MAIN_PROOF_REPLAY {rename moved name} declarations={constants.size}"

/-- Resume inspection from the isolated candidate. The caller authenticates
the retained object/dependency/source hashes and independently replays it.
This command never writes an accepted provider object or receipt. -/
private def inspectCandidate (candidate directory : System.FilePath) : IO Unit := do
  initSearchPath (← findSysroot)
  let resolved ← IO.FS.realPath (← findOLean candidateModule)
  let requested ← IO.FS.realPath candidate
  unless resolved == requested do
    throw (IO.userError s!"Candidate resolved to {resolved}, expected {requested}")
  let env ← importModules #[{module := `AxiomDedekindStableChallenge},
    {module := `Mathlib.Analysis.CStarAlgebra.Classes}, {module := candidateModule}] {}
  let originalInput ← readJson ((candidate.parent.getD ".") / "original-statement.json")
  saveStatementDiagnostics env originalInput directory "resumed-candidate-inspection"
  for name in [quantitative, outer] do
    let targetName := `AxiomMainArchived ++ name
    let some (.thmInfo info) := env.find? targetName
      | throw (IO.userError s!"Missing quarantined theorem: {targetName}")
    requireExactStatement env info.type statement s!"Quarantined theorem {targetName}"
    checkAxioms env targetName
  IO.println "AXIOM_MAIN_CANDIDATE_INSPECTION exact-target-match; diagnostic-only; accepted=false"

def run (args : List String) : IO Unit := do
  if let ["signature-capsule", path] := args then
    return ← checkSignatureCapsule (System.FilePath.mk path)
  if let ["inspect-candidate", candidate, directory] := args then
    return ← inspectCandidate (System.FilePath.mk candidate) (System.FilePath.mk directory)
  let target ← match args with
    | ["interface-stdin"] => pure none
    | ["proof-stdin", output] =>
      pure (some (System.FilePath.mk output, System.FilePath.mk (output ++ ".quarantine")))
    | ["proof-stdin", output, diagnostics] =>
      pure (some (System.FilePath.mk output, System.FilePath.mk diagnostics))
    | _ => throw (IO.userError
      "Use signature-capsule PATH, interface-stdin, proof-stdin OUTPUT_OLEAN [DIAGNOSTIC_DIR], or inspect-candidate CANDIDATE_OLEAN REPORT_DIR.")
  let exported ← LeanExport.parseStream (← IO.getStdin)
  IO.println s!"AXIOM_MAIN_PARSED declarations={exported.constMap.size}"
  let env ← nativeEnvironment
  checkInterface exported.constMap env
  if let some (output, diagnostics) := target then
    replayProof exported.constMap env output diagnostics

end AxiomMainNative

def main := AxiomMainNative.run
