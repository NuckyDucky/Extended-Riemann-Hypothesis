import Lean.Elab.Command
import Lean.Replay
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts
import Lean.Util.InstantiateLevelParams
import Lean.Util.ReplaceExpr
import LeanExport.Parse

/-! Replay the original Hecke theorem alone against the stable native challenge.
The two public adèle-ring dependencies are preserved after independently replaying the
archived instance's private declarations under distinct names and checking its value. -/

open Lean

namespace HuNative

private def helpers : List Name :=
  [`HeckeSevenEighths.HeckeCharacter, `HeckeSevenEighths.IsUnramifiedAt,
    `HeckeSevenEighths.primeValue, `HeckeSevenEighths.coeff]

private def coeffProofs : Array Name :=
  #[`HeckeSevenEighths.coeff._proof_1, `HeckeSevenEighths.coeff._proof_2,
    `HeckeSevenEighths.coeff._proof_3]

-- These auxiliaries occur in the elaborated helper definitions. Reusing their
-- names is permitted only after checking their original theorem types and bodies.
private def isHelperProof : Name → Bool
  | .str parent leaf => helpers.contains parent && leaf.startsWith "_proof_"
  | _ => false

private def root : Name := `HeckeSevenEighths.heckeL_zeroFree
private def stableStatement : Name := `HeckeSevenEighths.heckeL_zeroFreeStatement
private def adeleInstance : Name := `NumberField.instCommRingAdeleRing
private def principalSubgroup : Name := `NumberField.IdeleGroup.principalSubgroup
private def completionValuation : Name := `IsDedekindDomain.HeightOneSpectrum.adicCompletion.instValuedWithZeroMultiplicativeInt
private def completionHomomorphism : Name := `NumberField.IdeleClassGroup.ofAdicCompletion
private def instanceAnchors : Array Name :=
  #[adeleInstance, principalSubgroup, completionValuation, completionHomomorphism]
private def standard : NameSet := .ofList [`propext, `Classical.choice, `Quot.sound]

private def rename (moved : NameSet) (name : Name) : Name :=
  if moved.contains name then `HuArchived ++ name else name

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
  | .thmInfo a, .thmInfo b =>
    !(coeffProofs.contains a.name || isHelperProof a.name) ||
      (a.levelParams == b.levelParams && a.type == b.type && a.value == b.value)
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

private def helperAgreement (env : Environment) (archive : Constants)
    (moved : NameSet := {}) : IO Unit := do
  for name in helpers do
    let some saved := archive[name]? | throw (IO.userError s!"Missing exact original helper {name}")
    let saved := relocate moved saved
    unless saved.name == name do
      throw (IO.userError s!"The proof delta relocated the public interface helper {name}")
    let some current := env.find? name | throw (IO.userError s!"Missing stable native helper {name}")
    let some owner := env.getModuleIdxFor? name | throw (IO.userError s!"Missing native owner {name}")
    unless env.allImportedModuleNames[owner.toNat]! == `HeckeStableChallenge do
      throw (IO.userError s!"Unexpected stable owner {name}")
    let .defnInfo _ := saved | throw (IO.userError s!"Original helper is not transparent: {name}")
    let .defnInfo _ := current | throw (IO.userError s!"Stable helper is not transparent: {name}")
    unless compatible env saved current do
      let missing := (signatureDeps saved).filter fun n => (env.find? n).isNone
      throw (IO.userError s!"Native helper type or value differs: {name}; missing native references: {missing}")
    IO.println s!"HU_NATIVE_HELPER_AGREEMENT {name}"
  for name in coeffProofs do
    let some (.thmInfo original) := archive[name]? |
      throw (IO.userError s!"Missing exact original coefficient proof {name}")
    let some (.thmInfo current) := env.find? name |
      throw (IO.userError s!"Missing stable native coefficient proof {name}")
    let some owner := env.getModuleIdxFor? name |
      throw (IO.userError s!"Missing stable coefficient proof owner {name}")
    unless !moved.contains name && env.allImportedModuleNames[owner.toNat]! == `HeckeStableChallenge &&
        compatible env (relocate moved (.thmInfo original)) (.thmInfo current) do
      throw (IO.userError s!"Original coefficient proof type, value, or native owner differs: {name}")
    IO.println s!"HU_NATIVE_COEFF_PROOF_AGREEMENT {name}"
  for (name, info) in archive do
    if !isHelperProof name then continue
    let .thmInfo original := info |
      throw (IO.userError s!"Original helper auxiliary is not a theorem: {name}")
    let some (.thmInfo current) := env.find? name |
      throw (IO.userError s!"Missing stable native helper proof {name}")
    let some owner := env.getModuleIdxFor? name |
      throw (IO.userError s!"Missing stable helper proof owner {name}")
    unless !moved.contains name && env.allImportedModuleNames[owner.toNat]! == `HeckeStableChallenge &&
        compatible env (relocate moved (.thmInfo original)) (.thmInfo current) do
      throw (IO.userError s!"Original helper proof universe parameters, type, value, or native owner differs: {name}")
    IO.println s!"HU_NATIVE_HELPER_PROOF_AGREEMENT {name}"

private def checkedInstanceSupport (env : Environment) (archive : Constants) (instanceName : Name) :
    IO (Environment × NameSet) := do
  let some original := archive[instanceName]? | throw (IO.userError s!"Missing original instance {instanceName}")
  let recursors := recursorsFor archive
  let mut pending := signatureDeps original
  let mut offset := 0
  let mut support : Constants := {}
  while offset < pending.size do
    let name := pending[offset]!
    offset := offset + 1
    if support.contains name || name == instanceName ||
        ((env.find? name).isSome && !instanceName.isPrefixOf name) then continue
    let some info := archive[name]? | throw (IO.userError s!"Missing archived instance dependency: {name}")
    if info.isUnsafe || info.isPartial then
      throw (IO.userError s!"Unsafe or partial instance dependency: {name}")
    if let .axiomInfo _ := info then throw (IO.userError s!"The instance support cannot introduce an axiom: {name}")
    if let .quotInfo _ := info then throw (IO.userError s!"The instance support cannot introduce a quotient: {name}")
    support := support.insert name info
    pending := pending ++ signatureDeps info ++ family archive recursors info
    if let some value := info.value? (allowOpaque := true) then
      pending := pending ++ value.getUsedConstants
  let moved : NameSet := support.fold (fun names name _ => names.insert name) {}
  let translated : Constants := support.fold (fun result _ info =>
    let renamed := relocate moved info
    result.insert renamed.name renamed) {}
  let checked ← env.toKernelEnv.replay translated
  let native := Environment.ofKernelEnv checked
  IO.println s!"HU_NATIVE_INSTANCE_SUPPORT {instanceName} declarations={support.size}"
  return (native, moved)

private def prepareInstanceAnchors (env : Environment) (archive : Constants) : IO (Environment × NameSet) := do
  let (withAdele, adeleSupport) ← checkedInstanceSupport env archive adeleInstance
  let (withValuation, valuationSupport) ← checkedInstanceSupport withAdele archive completionValuation
  let support := valuationSupport.toList.foldl (fun names name => names.insert name) adeleSupport
  return (withValuation, support)

private def verifyInstanceAnchors (env : Environment) (archive : Constants) (moved : NameSet) : IO Unit := do
  for name in instanceAnchors do
    unless !moved.contains name do
      throw (IO.userError s!"The stable instance anchor was relocated: {name}")
    let some original := archive[name]? | throw (IO.userError s!"Missing original instance anchor: {name}")
    let some stable := env.find? name | throw (IO.userError s!"Missing stable instance anchor: {name}")
    let some owner := env.getModuleIdxFor? name | throw (IO.userError s!"Missing stable instance owner: {name}")
    let expectedOwner := if name == completionValuation then `Mathlib.RingTheory.DedekindDomain.AdicValuation
      else `Mathlib.NumberTheory.NumberField.AdeleRing
    unless env.allImportedModuleNames[owner.toNat]! == expectedOwner do
      throw (IO.userError s!"Unexpected native owner of checked anchor: {name}")
    if name == completionHomomorphism then
      let .defnInfo saved := original |
        throw (IO.userError "The archived completion homomorphism is not transparent.")
      let .defnInfo current := stable |
        throw (IO.userError "The stable completion homomorphism is not transparent.")
      unless compatible env original stable && saved.type == current.type && saved.value == current.value do
        throw (IO.userError "The original completion homomorphism type or value changed.")
      -- Recheck the original definition against the native dependencies and keep its public name.
      let archived := relocate (.ofList [name]) original
      let kernel ← env.toKernelEnv.replay (({} : Constants).insert archived.name archived)
      let some issued := (Environment.ofKernelEnv kernel).find? archived.name |
        throw (IO.userError "The stable kernel did not recheck the archived completion homomorphism.")
      unless issued.type == archived.type && issued.value? == archived.value? do
        throw (IO.userError "The replayed completion homomorphism changed its original type or proof value.")
      IO.println s!"HU_NATIVE_EXACT_COMPLETION_HOMOMORPHISM {name}"
    else
      unless compatible env (relocate moved original) stable do
        throw (IO.userError s!"Original value of the checked instance anchor disagrees: {name}")
    IO.println s!"HU_NATIVE_INSTANCE_ANCHOR {name}"

private def canonicalOwner (env : Environment) (name : Name) : Bool :=
  match env.getModuleIdxFor? name with
  | none => false
  | some owner =>
    let moduleName := env.allImportedModuleNames[owner.toNat]!
    ((helpers.contains name || coeffProofs.contains name ||
        (isHelperProof name && match env.find? name with
          | some (.thmInfo _) => true
          | _ => false)) && moduleName == `HeckeStableChallenge) ||
      moduleName == `Batteries.Classes.RatCast ||
      [`Mathlib, `Init, `Lean, `Std].any (·.isPrefixOf moduleName)

-- An unchanged inductive name and outer type do not fix the types at projection indices.
-- In particular, the original MulEquivClass has a direct map_mul field, while the
-- stable version stores a MulHomClass parent. Reuse must compare constructor types.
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

-- Reuse also requires agreement with the transported types of constructor fields.
private def movesConstructorDependency (archive : Constants) (familyNames : Array Name)
    (moved : NameSet) : Bool :=
  familyNames.any fun name =>
    match archive[name]? with
    | some (ConstantInfo.ctorInfo ctor) => ctor.type.getUsedConstants.any moved.contains
    | _ => false

private def closurePass (env : Environment) (archive : Constants) (recursors : Recursors)
    (targets : Array Name) (forced checkedSupport : NameSet) (memo : Std.HashMap Name Bool) :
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
    if seen.contains n || checkedSupport.contains n || instanceAnchors.contains n then continue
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
        -- Inspect signatures so a relocated constructor dependency can propagate.
        todo := todo ++ signature
        continue
    if helpers.contains n then
      let changed := (signature ++ familyNames).filter moved.contains
      throw (IO.userError s!"Helper {n} would require relocation. Changed direct dependencies: {changed}")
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
    (targets : Array Name) (forced checkedSupport : NameSet) (memo : Std.HashMap Name Bool)
    (pass : Nat := 1) : IO (Constants × NameSet) := do
  let (selected, moved, cache) ← closurePass env archive recursors targets forced checkedSupport memo
  IO.println s!"HU_NATIVE_CLOSURE pass={pass} selected={selected.size} relocated={moved.size}"
  if moved.size == forced.size then return (selected, moved)
  closedDelta env archive recursors targets moved checkedSupport cache (pass + 1)

private def nativeEnvironment (originalMathlib : Bool) : IO Environment := do
  initSearchPath (← findSysroot)
  let modules : Array Import := #[{module := `HeckeStableChallenge}]
  importModules (if originalMathlib then modules.push {module := `Mathlib} else modules) {}

private def readExport (file : System.FilePath) : IO LeanExport.ExportedEnv :=
  IO.FS.withFile file .read fun handle => LeanExport.parseStream (.ofHandle handle)

private def checkAxioms (env : Environment) (name : Name) : IO Unit := do
  let (axs, _) ← (Lean.collectAxioms name : CoreM (Array Name)).toIO
    {fileName := "HuNativeReplay", fileMap := default} {env}
  unless axs.all standard.contains do throw (IO.userError s!"Nonstandard transitive native proof axioms: {axs}")
  IO.println s!"HU_NATIVE_AXIOMS {name} {axs}"

private def verifyRenamedIdentity (archive : Constants) (checked : Environment) (moved : NameSet)
    (originalName : Name) : IO TheoremVal := do
  let some (.thmInfo original) := archive[originalName]?
    | throw (IO.userError s!"Missing actual original theorem {originalName}")
  unless original.levelParams.isEmpty do throw (IO.userError s!"Unexpected theorem level parameters: {originalName}")
  let targetName := rename moved originalName
  let some (.thmInfo transported) := checked.find? targetName
    | throw (IO.userError s!"The stable kernel did not issue the transported theorem: {originalName}")
  unless transported.value == changeExpr moved original.value && transported.type == changeExpr moved original.type do
    throw (IO.userError s!"The accepted theorem differs from the original renamed proof term or type: {originalName}")
  pure transported

private def exactModuleImports (env : Environment) (data : Array ConstantInfo) : Array Import := Id.run do
  let mut owners : NameSet := .ofList [`HeckeStableChallenge]
  for info in data do
    let mut names := signatureDeps info
    if let some value := info.value? (allowOpaque := true) then
      names := names ++ value.getUsedConstants
    for n in names do
      if let some i := env.getModuleIdxFor? n then
        owners := owners.insert env.allImportedModuleNames[i.toNat]!
  return owners.toList.toArray.map fun moduleName => { module := moduleName }

-- Diagnostics are deliberately separate from native_gate.py's accepted provider receipt.
-- Saving these files never bypasses replay or changes the theorem to be checked.
private def writeDiagnostic (file : String) (data : Json) : IO Unit := do
  match ← IO.getEnv "HU_NATIVE_DIAGNOSTICS" with
  | none => pure ()
  | some path =>
    let directory := System.FilePath.mk path
    IO.FS.createDirAll directory
    IO.FS.writeFile (directory / file) (data.pretty ++ "\n")

private def declarationDiagnostic (info : ConstantInfo) : Json :=
  Json.mkObj [
    ("name", toJson info.name.toString),
    ("levelParameters", toJson (info.levelParams.map Name.toString)),
    ("typeExpr", toJson (reprStr info.type)),
    ("typeConstants", toJson (info.type.getUsedConstants.map Name.toString)),
    ("constructors", match info with
      | .inductInfo value => toJson (value.ctors.map Name.toString)
      | _ => Json.null),
    ("constructorParent", match info with
      | .ctorInfo value => toJson value.induct.toString
      | _ => Json.null),
    ("valueExpr", match info.value? (allowOpaque := true) with
      | some value => toJson (reprStr value)
      | none => Json.null)]

private def saveHelperProofDiagnostics (env : Environment) (archive : Constants)
    (moved : NameSet) (phase : String) : IO Unit := do
  let mut declarations : Array Json := #[]
  for (name, original) in archive do
    if !isHelperProof name then continue
    let saved := relocate moved original
    let native := env.find? name
    let owner := (env.getModuleIdxFor? name).map fun index =>
      env.allImportedModuleNames[index.toNat]!.toString
    declarations := declarations.push <| Json.mkObj [
      ("name", toJson name.toString),
      ("relocated", toJson (moved.contains name)),
      ("nativeOwner", toJson owner),
      ("exactLevelParameters", toJson (native.any fun info => saved.levelParams == info.levelParams)),
      ("exactType", toJson (native.any fun info => saved.type == info.type)),
      ("exactValue", toJson (native.any fun info => saved.value? == info.value?)),
      ("original", declarationDiagnostic original),
      ("native", match native with
        | some info => declarationDiagnostic info
        | none => Json.null),
      ("renamed", declarationDiagnostic saved)]
  writeDiagnostic s!"helper-proofs-{phase}.json" <| Json.mkObj [
    ("schema", toJson "hu-helper-proof-agreement-v1"),
    ("accepted", toJson false),
    ("phase", toJson phase),
    ("declarations", Json.arr declarations)]

private def saveLayoutDiagnostics (env : Environment) (archive : Constants)
    (recursors : Recursors) (selected : Constants) (moved : NameSet) (phase : String) : IO Unit := do
  let parents : Array Name := #[`MulEquivClass, `AddEquivClass]
  let mut names : Array Name := #[
    `MulEquivClass.map_mul, `MulEquivClass.toMulHomClass, `MulEquivClass.instMulHomClass,
    `AddEquivClass.map_add, `AddEquivClass.toAddHomClass, `AddEquivClass.instAddHomClass]
  let mut families : Array Json := #[]
  for parent in parents do
    let original := archive[parent]?
    let members := match original with
      | some info => family archive recursors info
      | none => #[parent]
    names := names ++ members
    families := families.push <| Json.mkObj [
      ("parent", toJson parent.toString),
      ("originalPresent", toJson original.isSome),
      ("constructorsCompatible", toJson (compatibleConstructors env archive members)),
      ("hasMovedConstructorDependency", toJson (movesConstructorDependency archive members moved))]
  let mut seen : NameSet := {}
  let mut declarations : Array Json := #[]
  for name in names do
    if seen.contains name then continue
    seen := seen.insert name
    let original := archive[name]?
    let native := env.find? name
    declarations := declarations.push <| Json.mkObj [
      ("name", toJson name.toString),
      ("selected", toJson (selected.contains name)),
      ("relocated", toJson (moved.contains name)),
      ("original", match original with
        | some info => declarationDiagnostic info
        | none => Json.null),
      ("native", match native with
        | some info => declarationDiagnostic info
        | none => Json.null),
      ("renamed", match original with
        | some info => declarationDiagnostic (relocate moved info)
        | none => Json.null)]
  writeDiagnostic s!"constructor-layout-{phase}.json" <| Json.mkObj [
    ("schema", toJson "hu-constructor-layout-v1"),
    ("accepted", toJson false),
    ("phase", toJson phase),
    ("selectedDeclarations", toJson selected.size),
    ("relocatedNames", toJson moved.size),
    ("families", Json.arr families),
    ("declarations", Json.arr declarations)]

private def saveReplayStatus (phase : String) (kernelCompleted gatesCompleted : Bool)
    (detail : String := "") : IO Unit :=
  writeDiagnostic "replay-status.json" <| Json.mkObj [
    ("schema", toJson "hu-native-replay-diagnostic-v1"),
    ("accepted", toJson false),
    ("phase", toJson phase),
    ("kernelReplayCompleted", toJson kernelCompleted),
    ("postReplayGatesCompleted", toJson gatesCompleted),
    ("detail", toJson detail),
    ("scope", toJson "Diagnostic only; native provider acceptance still requires the independent object and entry replays and native_gate.py issue.")]

-- A separately named checkpoint is never an accepted native provider.
private def candidateModule : Name := `HuTransportedCandidate

private def writeJson (path : System.FilePath) (value : Json) : IO Unit :=
  IO.FS.writeFile path (value.pretty ++ "\n")

private def readJson (path : System.FilePath) : IO Json := do
  match Json.parse (← IO.FS.readFile path) with
  | .ok value => pure value
  | .error message => throw (IO.userError s!"Invalid diagnostic JSON at {path}: {message}")

private def expectedStatement (env : Environment) : IO Expr := do
  let some info := env.find? stableStatement |
    throw (IO.userError s!"Missing exact native statement: {stableStatement}")
  let some value := info.value? (allowOpaque := true) |
    throw (IO.userError s!"The exact native statement has no definition body: {stableStatement}")
  pure value

-- Retain raw expressions before archive relocation. This does not execute a
-- second definitional-equality check or assert that the expressions agree.
private def saveStatementInput (archive : Constants) (env : Environment)
    (moved : NameSet) (directory : System.FilePath) : IO Unit := do
  IO.FS.createDirAll directory
  let some original := archive[root]? |
    throw (IO.userError s!"Missing original diagnostic theorem: {root}")
  let movedSignature := original.type.getUsedConstants.filter moved.contains
  let mut declarations : Array Json := #[]
  for name in movedSignature do
    let some archived := archive[name]? |
      throw (IO.userError s!"Missing moved signature declaration: {name}")
    declarations := declarations.push <| Json.mkObj [
      ("name", toJson name.toString),
      ("original", declarationDiagnostic archived),
      ("renamed", declarationDiagnostic (relocate moved archived)),
      ("native", match env.find? name with
        | some native => declarationDiagnostic native
        | none => Json.null),
      ("movedDirectDependencies", toJson (((signatureDeps archived).filter moved.contains).map Name.toString))]
  writeJson (directory / "original-statement.json") <| Json.mkObj [
    ("schema", toJson "hu-original-statement-v1"),
    ("accepted", toJson false),
    ("originalTheorem", toJson root.toString),
    ("transportedTheorem", toJson (rename moved root).toString),
    ("originalTypeExpr", toJson (reprStr original.type)),
    ("renamedTypeExpr", toJson (reprStr (changeExpr moved original.type))),
    ("originalTypeConstants", toJson (original.type.getUsedConstants.map Name.toString)),
    ("expectedStatementName", toJson stableStatement.toString),
    ("nativeExpandedTypeExpr", toJson (reprStr (← expectedStatement env))),
    ("movedSignatureConstants", toJson (movedSignature.map Name.toString)),
    ("movedSignatureDeclarations", Json.arr declarations)]

-- Kernel.isDefEqGuarded conflates a completed false comparison with an
-- exception. Preserve the actual result while requiring exactly the same match.
private def requireExactStatement (env : Environment) (type : Expr)
    (directory : System.FilePath) (phase : String) : IO Unit := do
  IO.FS.createDirAll directory
  let fields : List (String × Json) := [
    ("schema", toJson "hu-exact-statement-v1"),
    ("accepted", toJson false),
    ("phase", toJson phase),
    ("transportedTheorem", toJson (`HuArchived ++ root).toString),
    ("expectedStatementName", toJson stableStatement.toString),
    ("transportedTypeExpr", toJson (reprStr type)),
    ("transportedTypeConstants", toJson (type.getUsedConstants.map Name.toString)),
    ("nativeExpandedTypeExpr", toJson (reprStr (← expectedStatement env)))]
  let report := directory / "exact-statement.json"
  writeJson report <| Json.mkObj (fields ++ [
    ("comparisonCompleted", toJson false), ("status", toJson "comparison-started")])
  match Kernel.isDefEq env {} type (mkConst stableStatement) with
  | .ok isExact =>
    writeJson report <| Json.mkObj (fields ++ [
      ("comparisonCompleted", toJson true),
      ("status", toJson (if isExact then "match" else "mismatch")),
      ("matches", toJson isExact)])
    unless isExact do
      throw (IO.userError s!"The original transported theorem has a completed exact-interface mismatch: {stableStatement}")
  | .error error =>
    let message ← (error.toMessageData {}).toString
    writeJson report <| Json.mkObj (fields ++ [
      ("comparisonCompleted", toJson false),
      ("status", toJson "kernel-comparison-error"),
      ("matches", Json.null), ("error", toJson message)])
    throw (IO.userError s!"Exact stable interface comparison could not complete: {message}")

private def verifyTheorem (archive : Constants) (checked : Environment) (moved : NameSet)
    (originalName statement : Name) (directory : System.FilePath) : IO Unit := do
  unless statement == stableStatement do
    throw (IO.userError "Unexpected exact native statement")
  let transported ← verifyRenamedIdentity archive checked moved originalName
  let targetName := rename moved originalName
  requireExactStatement checked transported.type directory "initial-transport"
  checkAxioms checked targetName
  IO.println s!"HU_NATIVE_EXACT_TYPE {targetName} {statement}"

-- The caller authenticates the saved source/object hashes. This command only
-- diagnoses a separately named candidate; it never saves an accepted provider.
private def inspectCandidate (candidate directory : System.FilePath) : IO Unit := do
  initSearchPath (← findSysroot)
  let resolved ← IO.FS.realPath (← findOLean candidateModule)
  let requested ← IO.FS.realPath candidate
  unless resolved == requested do
    throw (IO.userError s!"Candidate resolved to {resolved}, expected {requested}")
  let env ← importModules #[{module := `HeckeStableChallenge, importAll := true},
    {module := candidateModule, importAll := true}] {}
  let targetName := `HuArchived ++ root
  let some (.thmInfo info) := env.find? targetName |
    throw (IO.userError s!"Missing quarantined theorem: {targetName}")
  IO.FS.createDirAll directory
  let original ← readJson ((candidate.parent.getD ".") / "original-statement.json")
  writeJson (directory / "original-statement.json") original
  checkAxioms env targetName
  requireExactStatement env info.type directory "fresh-process-candidate-inspection"
  IO.println "HU_NATIVE_CANDIDATE_INSPECTION exact-target-match; diagnostic-only; accepted=false"

-- MEMORY_REPAIR_BOUNDARY: every earlier trust/selection/checking definition is unchanged.

private def memorySnapshot (phase : String) (originalCount selectedCount
    remainingOriginals relocatedCount : Nat) : IO Unit := do
  let raw ← try IO.FS.readFile "/proc/self/status" catch _ => pure "process status unavailable"
  let rows := (raw.splitOn "\n").filter fun row =>
    ["VmRSS:", "VmHWM:", "VmSize:"].any (fun (tag : String) => row.startsWith tag)
  let report := Json.mkObj [
    ("schema", toJson "hu-memory-progress-v1"), ("accepted", toJson false),
    ("phase", toJson phase), ("originalDeclarations", toJson originalCount),
    ("selectedDeclarations", toJson selectedCount),
    ("remainingOriginalEntries", toJson remainingOriginals),
    ("relocatedEntries", toJson relocatedCount),
    ("processMemoryStatus", toJson rows),
    ("scope", toJson "Resource observations only; no proof or provider acceptance")]
  writeDiagnostic s!"memory-{phase}.json" report
  writeDiagnostic "memory-progress.json" report
  IO.println s!"HU_NATIVE_MEMORY phase={phase} original={originalCount} selected={selectedCount} remaining={remainingOriginals} relocated={relocatedCount} {String.intercalate " | " rows}"

private def writeNameSnapshot (file : String) (names : Array Name) : IO Unit := do
  match ← IO.getEnv "HU_NATIVE_DIAGNOSTICS" with
  | none => pure ()
  | some path =>
    let directory := System.FilePath.mk path
    IO.FS.createDirAll directory
    -- Stream JSON strings individually; never construct one large JSON tree.
    IO.FS.withFile (directory / file) .write fun handle => do
      for name in names do handle.putStrLn ((toJson name.toString).compress)

private structure OriginalWitnesses where
  constants : Constants
  names : Array Name
  helperProofNames : Array Name

private def validateWitnesses (witnesses : OriginalWitnesses) : IO Unit := do
  let expected : NameSet := .ofList witnesses.names.toList
  unless expected.size == witnesses.names.size && witnesses.constants.size == expected.size &&
      witnesses.names.all witnesses.constants.contains do
    throw (IO.userError "The original witness capsule lost a captured declaration or has ambiguous names")
  let fixed := #[root] ++ helpers.toArray ++ coeffProofs ++ instanceAnchors
  unless fixed.all expected.contains do
    throw (IO.userError "The original witness capsule omits a mandatory root, helper, proof, or anchor")
  let capturedProofs : NameSet := .ofList witnesses.helperProofNames.toList
  let actualProofs : NameSet := witnesses.constants.fold (fun names name _ =>
    if isHelperProof name then names.insert name else names) {}
  unless capturedProofs.size == witnesses.helperProofNames.size &&
      capturedProofs.size == actualProofs.size &&
      witnesses.helperProofNames.all (fun name => isHelperProof name && actualProofs.contains name) do
    throw (IO.userError "The original witness capsule changed the complete captured helper-proof set")

private def retainOriginalWitnesses (archive : Constants) : IO OriginalWitnesses := do
  let helperProofNames := archive.fold (fun names name _ =>
    if isHelperProof name then names.push name else names) (#[] : Array Name)
  let required : NameSet := .ofList
    (root :: helpers ++ coeffProofs.toList ++ instanceAnchors.toList ++ helperProofNames.toList)
  let names := required.toList.toArray
  let mut constants : Constants := {}
  for name in names do
    let some original := archive[name]? |
      throw (IO.userError s!"Missing original witness required after replay: {name}")
    unless original.name == name do
      throw (IO.userError s!"Original archive key and declaration name differ: {name}")
    constants := constants.insert name original
  -- ConstantInfo equality includes the original type, value, universes, and
  -- constructor/recursor metadata. Nothing in this capsule is renamed.
  unless names.all (fun name => constants[name]? == archive[name]?) do
    throw (IO.userError "Retaining the post-replay witnesses changed an original declaration")
  let result : OriginalWitnesses := { constants, names, helperProofNames }
  validateWitnesses result
  writeDiagnostic "original-witness-capsule.json" <| Json.mkObj [
    ("schema", toJson "hu-original-witness-capsule-v1"), ("accepted", toJson false),
    ("originalDeclarations", toJson archive.size),
    ("retainedDeclarations", toJson constants.size),
    ("retainedNames", toJson (names.map Name.toString)),
    ("allHelperProofNamesFromFullArchive", toJson (helperProofNames.map Name.toString)),
    ("exactOriginalConstantInfoValues", toJson true),
    ("scope", toJson "Exact original inputs for unchanged post-replay validation; not a proof checkpoint")]
  return result

private structure PreparedReplay where
  base : Environment
  env : Environment
  selected : Constants
  moved : NameSet
  witnesses : OriginalWitnesses
  originalCount : Nat
  selectedCount : Nat
  movedCount : Nat

-- This boundary must remain non-inlined: the complete export and closure
-- indexes leave scope before any second map of relocated declarations grows.
@[noinline] private def prepareReplay (source target : System.FilePath) : IO PreparedReplay := do
  saveReplayStatus "archive-parsing" false false
  memorySnapshot "before-archive-parse" 0 0 0 0
  let exported ← readExport source
  let originalCount := exported.constMap.size
  IO.println s!"HU_NATIVE_PARSED declarations={originalCount}"
  memorySnapshot "archive-parsed" originalCount 0 originalCount 0
  let base ← nativeEnvironment true
  IO.println s!"HU_NATIVE_MATHLIB_CONTEXT imports={base.allImportedModuleNames.size}"
  memorySnapshot "native-environment-loaded" originalCount 0 originalCount 0
  saveHelperProofDiagnostics base exported.constMap {} "proof-before"
  helperAgreement base exported.constMap
  let (env, alreadyChecked) ← prepareInstanceAnchors base exported.constMap
  verifyInstanceAnchors env exported.constMap alreadyChecked
  let some (.thmInfo _) := exported.constMap[root]? | throw (IO.userError s!"Missing original proof {root}")
  let recursors := recursorsFor exported.constMap
  saveLayoutDiagnostics env exported.constMap recursors {} alreadyChecked "before"
  saveReplayStatus "closure-selection" false false
  let (selected, moved) ← try
    closedDelta env exported.constMap recursors
      (#[root] ++ helpers.toArray) (alreadyChecked.insert root) alreadyChecked {}
  catch error =>
    saveReplayStatus "closure-selection-failed" false false (toString error)
    throw error
  saveLayoutDiagnostics env exported.constMap recursors selected moved "selected"
  let quarantine := (target.parent.getD ".") / ".." / "quarantine"
  saveStatementInput exported.constMap env moved quarantine
  let witnesses ← retainOriginalWitnesses exported.constMap
  let selectedCount := selected.size
  let movedCount := moved.size
  memorySnapshot "selection-completed-before-release" originalCount selectedCount selectedCount 0
  saveReplayStatus "preparation-completed" false false
    s!"selected={selectedCount}; witnesses={witnesses.constants.size}; no relocated map or kernel replay yet"
  return { base, env, selected, moved, witnesses, originalCount, selectedCount, movedCount }

-- The selected map is an owned parameter. Only Name keys survive iteration;
-- retaining selected.toList or an array of ConstantInfo would defeat erasure.
@[noinline] private def consumeRelocation (env : Environment) (moved : NameSet)
    (originalCount expectedCount : Nat) (selected : Constants)
    (emitMetrics : Bool := true) : IO Constants := do
  let names := selected.fold (fun keys name _ => keys.push name) (#[] : Array Name)
  unless names.size == expectedCount && selected.size == expectedCount &&
      (NameSet.ofList names.toList).size == expectedCount do
    throw (IO.userError "Selected-name snapshot does not match the captured declaration count")
  -- This is selected's last use; no original-map alias is retained below.
  let mut remaining := selected
  let mut renamed : Constants := {}
  if emitMetrics then
    writeNameSnapshot "selected-original-names.jsonl" names
    writeNameSnapshot "relocated-original-names.jsonl" moved.toList.toArray
    writeDiagnostic "relocation-selection.json" <| Json.mkObj [
      ("accepted", toJson false), ("selectedDeclarations", toJson expectedCount),
      ("relocatedNames", toJson moved.size),
      ("selectedNameFile", toJson "selected-original-names.jsonl"),
      ("relocatedNameFile", toJson "relocated-original-names.jsonl"),
      ("scope", toJson "Name-only construction evidence; cannot resume or accept a proof by itself")]
    memorySnapshot "relocation-started" originalCount expectedCount remaining.size 0
  for name in names do
    let some originalInfo := remaining[name]? |
      throw (IO.userError s!"Selected original declaration disappeared during relocation: {name}")
    unless originalInfo.name == name do
      throw (IO.userError s!"Selected key and original declaration name differ: {name}")
    remaining := remaining.erase name
    let info := relocate moved originalInfo
    unless (env.find? info.name).isNone && !renamed.contains info.name do
      throw (IO.userError s!"Native or renamed proof declaration collision: {info.name}")
    renamed := renamed.insert info.name info
    if emitMetrics && (renamed.size % 4096 == 0 || remaining.size == 0) then
      unless remaining.size + renamed.size == expectedCount do
        throw (IO.userError "Consuming relocation lost or duplicated an original declaration")
      saveReplayStatus "relocating-declarations" false false
        s!"completed={renamed.size}; remaining={remaining.size}; total={expectedCount}"
      memorySnapshot s!"relocation-{renamed.size}" originalCount expectedCount remaining.size renamed.size
  unless remaining.size == 0 && renamed.size == expectedCount do
    throw (IO.userError "Consuming relocation did not produce the exact selected declaration count")
  return renamed

-- A small hosted smoke exercises exact relocation output, dependency replay,
-- count rejection, and collision rejection without Mathlib or archive input.
private def memoryRepairSmoke : IO Unit := do
  let env ← mkEmptyEnvironment
  let a := `HuMemorySmoke.a
  let b := `HuMemorySmoke.b
  let definition (name : Name) (value : Expr) : DefinitionVal := {
    name, levelParams := [], type := mkSort (.succ .zero), value,
    hints := .regular 0, safety := .safe }
  let left : ConstantInfo := .defnInfo (definition a (mkSort .zero))
  let right : ConstantInfo := .defnInfo (definition b (mkConst a))
  let selected := (({} : Constants).insert a left).insert b right
  let moved : NameSet := .ofList [a, b]
  let expected := selected.fold (fun result _ info =>
    let relocated := relocate moved info
    result.insert relocated.name relocated) ({} : Constants)
  let actual ← consumeRelocation env moved 2 2 selected false
  unless actual.size == expected.size && expected.toList.all (fun (name, info) => actual[name]? == some info) do
    throw (IO.userError "Memory smoke: consuming relocation changed exact declaration values")
  let checked ← env.toKernelEnv.replay actual
  unless (Environment.ofKernelEnv checked).find? (rename moved b) == expected[rename moved b]? do
    throw (IO.userError "Memory smoke: dependency-ordered kernel replay changed the selected definition")
  let wrongCountRejected ← try
    let _ ← consumeRelocation env moved 2 3 selected false
    pure false
  catch _ => pure true
  unless wrongCountRejected do throw (IO.userError "Memory smoke: wrong selected count was accepted")
  let collisionRejected ← try
    let _ ← consumeRelocation (Environment.ofKernelEnv checked) moved 2 2 selected false
    pure false
  catch _ => pure true
  unless collisionRejected do throw (IO.userError "Memory smoke: native declaration collision was accepted")
  IO.println "HU_MEMORY_RELOCATION_SMOKE_PASS definitions=2 count-and-collision-rejections=2"

private def replayProof (source target : System.FilePath) : IO Unit := do
  -- Destructure immediately: retaining a PreparedReplay owner would keep its
  -- selected map alive while the consuming function tries to erase entries.
  let ⟨base, env, selected, moved, witnesses, originalCount, selectedCount, movedCount⟩ ←
    prepareReplay source target
  validateWitnesses witnesses
  let originals := witnesses.constants
  let quarantine := (target.parent.getD ".") / ".." / "quarantine"
  memorySnapshot "preparation-returned" originalCount selectedCount selectedCount 0
  saveReplayStatus "relocation-started" false false
  let renamed ← try
    consumeRelocation env moved originalCount selectedCount selected
  catch error =>
    saveReplayStatus "relocation-failed" false false (toString error)
    throw error
  memorySnapshot "relocation-completed" originalCount selectedCount 0 renamed.size
  saveReplayStatus "kernel-replay-started" false false
  let checkedKernel ← try
    env.toKernelEnv.replay renamed
  catch error =>
    saveReplayStatus "kernel-replay-failed" false false (toString error)
    throw error
  saveReplayStatus "kernel-replay-completed" true false
  memorySnapshot "kernel-replay-completed" originalCount selectedCount 0 selectedCount
  let checked := Environment.ofKernelEnv checkedKernel
  try
    verifyInstanceAnchors checked originals moved
    saveHelperProofDiagnostics checked originals moved "proof-after"
    helperAgreement checked originals moved
    let _ ← verifyRenamedIdentity originals checked moved root
    let candidateConstants := checkedKernel.constants.map₂.toList.toArray.map Prod.snd
    unless candidateConstants.any (·.name == rename moved root) do
      throw (IO.userError s!"The candidate payload is missing the replayed theorem {root}")
    let candidate := quarantine / "HuTransportedCandidate.olean"
    saveModuleData candidate candidateModule {
      isModule := false, imports := exactModuleImports base candidateConstants,
      constNames := candidateConstants.map (·.name), constants := candidateConstants,
      extraConstNames := #[], entries := #[]}
    writeJson (quarantine / "candidate-checkpoint.json") <| Json.mkObj [
      ("schema", toJson "hu-quarantined-candidate-v1"),
      ("accepted", toJson false),
      ("scope", toJson "diagnostic-only candidate; not a native Hu provider"),
      ("candidateModule", toJson candidateModule.toString),
      ("kernelReplayCompleted", toJson true),
      ("sourceIdentityChecksPassed", toJson true),
      ("postReplayHelperAndAnchorChecksPassed", toJson true),
      ("exactTargetChecked", toJson false),
      ("axiomCheckCompleted", toJson false),
      ("independentReplayCompleted", toJson false),
      ("expectedStatementName", toJson stableStatement.toString),
      ("selectedDeclarations", toJson selectedCount),
      ("relocatedDeclarations", toJson movedCount),
      ("savedDeclarations", toJson candidateConstants.size)]
    saveReplayStatus "candidate-saved-before-exact-target" true false
    IO.println s!"HU_NATIVE_QUARANTINED_CANDIDATE {candidateModule} accepted=false"
    verifyTheorem originals checked moved root stableStatement quarantine
  catch error =>
    saveReplayStatus "post-replay-validation-failed" true false (toString error)
    throw error
  saveReplayStatus "post-replay-gates-passed" true true
  let constants := checkedKernel.constants.map₂.toList.toArray.map Prod.snd
  unless constants.any (·.name == rename moved root) do
    throw (IO.userError s!"The native module is missing {root}.")
  let imports := exactModuleImports base constants
  saveModuleData target `HuTransportedProof {
    isModule := false, imports, constNames := constants.map (·.name), constants,
    extraConstNames := #[], entries := #[]}
  saveReplayStatus "native-object-saved" true true
  IO.println s!"HU_NATIVE_PROOF_REPLAY {rename moved root} declarations={constants.size} imports={imports.size}"

def run : List String → IO Unit
  | ["smoke"] => do
    memoryRepairSmoke
    IO.println "HU_NATIVE_DRIVER_OK"
  | ["interface", source] => do
    let exported ← readExport source
    let base ← nativeEnvironment false
    saveHelperProofDiagnostics base exported.constMap {} "interface-before"
    helperAgreement base exported.constMap
    let (checked, moved) ← prepareInstanceAnchors base exported.constMap
    verifyInstanceAnchors checked exported.constMap moved
    saveHelperProofDiagnostics checked exported.constMap moved "interface-after"
    helperAgreement checked exported.constMap moved
    IO.println "HU_NATIVE_INTERFACE_AGREEMENT"
  | ["proof", source, target] => replayProof source target
  | ["inspect-candidate", candidate, directory] => inspectCandidate candidate directory
  | _ => throw (IO.userError "Use smoke, interface EXPORT, proof EXPORT OUTPUT_OLEAN, or inspect-candidate CANDIDATE_OLEAN REPORT_DIR.")

end HuNative

def main := HuNative.run
