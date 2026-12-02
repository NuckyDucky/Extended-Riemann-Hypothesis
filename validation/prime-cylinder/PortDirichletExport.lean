import Lean.Elab.Command
import Lean.Replay
import Lean.Util.InstantiateLevelParams
import Lean.Util.ReplaceExpr
import Lean.Util.FoldConsts

/-! Transport a published proof term to the field checkout. When Mathlib changed a
declaration's type, keep the original declaration under a fresh name. All transferred
terms are checked by the current kernel before the new module is written. -/
open Lean Elab Command

namespace DirichletPort

private def rename (moved : NameSet) (n : Name) : Name :=
  if moved.contains n then `Dirichlet435 ++ n else n

private partial def changeExpr (moved : NameSet) (e : Expr) : Expr :=
  e.replace fun t => match t with
    | .const n l => if moved.contains n then some (.const (rename moved n) l) else none
    | .proj n i a => if moved.contains n then some (.proj (rename moved n) i (changeExpr moved a)) else none
    | _ => none

private def changeInfo (moved : NameSet) (ci : ConstantInfo) : ConstantInfo :=
  let rn := rename moved
  let re := changeExpr moved
  let val : ConstantVal := {ci.toConstantVal with name := rn ci.name, type := re ci.type}
  match ci with
  | .defnInfo v => .defnInfo {v with toConstantVal := val, value := re v.value, all := v.all.map rn}
  | .thmInfo v => .thmInfo {v with toConstantVal := val, value := re v.value, all := v.all.map rn}
  | .opaqueInfo v => .opaqueInfo {v with toConstantVal := val, value := re v.value, all := v.all.map rn}
  | .inductInfo v => .inductInfo {v with toConstantVal := val, all := v.all.map rn, ctors := v.ctors.map rn}
  | .ctorInfo v => .ctorInfo {v with toConstantVal := val, induct := rn v.induct}
  | .recInfo v => .recInfo {v with
      toConstantVal := val
      all := v.all.map rn
      rules := v.rules.map fun r => {r with ctor := rn r.ctor, rhs := re r.rhs}}
  | .axiomInfo v => .axiomInfo {v with toConstantVal := val}
  | .quotInfo v => .quotInfo {v with toConstantVal := val}

private def sameExpr (env : Environment) (old localDecl : ConstantInfo) (a b : Expr) : Bool :=
  old.levelParams.length == localDecl.levelParams.length &&
    (a == b ||
      Kernel.isDefEqGuarded env {}
        (a.instantiateLevelParams old.levelParams (localDecl.levelParams.map Level.param)) b)

private def compatible (env : Environment) (old localDecl : ConstantInfo) : Bool :=
  sameExpr env old localDecl old.type localDecl.type &&
  match old, localDecl with
  | .defnInfo a, .defnInfo b => sameExpr env old localDecl a.value b.value
  | .thmInfo _, .thmInfo _ | .axiomInfo _, .axiomInfo _ | .quotInfo _, .quotInfo _
  | .opaqueInfo _, .opaqueInfo _ => true
  | .inductInfo a, .inductInfo b =>
    a.ctors == b.ctors && a.all == b.all && a.numParams == b.numParams && a.numIndices == b.numIndices
  | .ctorInfo a, .ctorInfo b =>
    a.induct == b.induct && a.cidx == b.cidx && a.numFields == b.numFields && a.numParams == b.numParams
  | .recInfo a, .recInfo b => a.all == b.all && a.numParams == b.numParams &&
    a.rules.length == b.rules.length &&
    (a.rules.zip b.rules).all fun (r, s) =>
      r.ctor == s.ctor && sameExpr env old localDecl r.rhs s.rhs
  | _, _ => false

private def family (archive : Std.HashMap Name ConstantInfo) (ci : ConstantInfo) : List Name := Id.run do
  let parents : List Name := match ci with
    | .inductInfo v => v.all
    | .ctorInfo v => [v.induct]
    | .recInfo v => v.all
    | _ => []
  let mut result := []
  for n in parents do
    if let some (ConstantInfo.inductInfo v) := archive[n]? then
      for p in v.all do
        if let some (ConstantInfo.inductInfo w) := archive[p]? then
          result := p :: (p.str "rec") :: w.ctors ++ result
  return result

private def signatureDeps (ci : ConstantInfo) : Array Name :=
  ci.type.getUsedConstants ++ match ci with
    | .defnInfo v => v.value.getUsedConstants
    | .inductInfo v => v.ctors.toArray ++ v.all.toArray
    | .ctorInfo v => #[v.induct]
    | .recInfo v => v.all.toArray ++ v.rules.toArray.flatMap (fun r => r.rhs.getUsedConstants)
    | _ => #[]

private def closurePass (env : Environment) (archive : Std.HashMap Name ConstantInfo)
    (root : Name) (forced : NameSet) (nativeFirst : Bool) : IO (Std.HashMap Name ConstantInfo × NameSet) := do
  let mut moved := forced
  let mut selected : Std.HashMap Name ConstantInfo := {}
  let mut seen : NameSet := {}
  let mut todo := #[root]
  let mut i := 0
  while i < todo.size do
    let n := todo[i]!
    i := i + 1
    if seen.contains n then continue
    seen := seen.insert n
    let some info := archive[n]? | throw (IO.userError s!"Missing from export: {n}")
    if let some native := env.find? n then
      if !forced.contains n && !(signatureDeps info).any forced.contains then
        if nativeFirst then continue
        let shapeOK := (family archive info).all fun member =>
          match archive[member]?, env.find? member with
          | some theirs, some ours => compatible env theirs ours && !(signatureDeps theirs).any forced.contains
          | none, _ => true
          | _, none => false
        if shapeOK && compatible env info native then continue
      moved := moved.insert n
      for member in family archive info do
        if archive.contains member then moved := moved.insert member
    if info.isUnsafe || info.isPartial then throw (IO.userError s!"Disallowed declaration: {n}")
    if let .axiomInfo _ := info then throw (IO.userError s!"Would need a new axiom: {n}")
    selected := selected.insert n info
    for dep in info.getUsedConstantsAsSet do todo := todo.push dep
    todo := todo ++ (family archive info).toArray.filter archive.contains
  return (selected, moved)

private partial def closure (env : Environment) (archive : Std.HashMap Name ConstantInfo)
    (root : Name) (forced : NameSet) (nativeFirst : Bool) : IO (Std.HashMap Name ConstantInfo × NameSet) := do
  let (selected, moved) ← closurePass env archive root forced nativeFirst
  if moved.size = forced.size then return (selected, moved)
  closure env archive root moved nativeFirst

/- A reused definition can hide a relocated structure through an abbreviation.
   Follow those signature dependencies even when the abbreviation itself was
   available in both environments. The kernel still checks every translated term. -/
private abbrev SignatureUsers := Std.HashMap Name (Array Name)

private def indexSignatureUsers (archive : Std.HashMap Name ConstantInfo) : SignatureUsers := Id.run do
  let mut index : SignatureUsers := {}
  for (n, ci) in archive do
    for d in signatureDeps ci do
      index := index.alter d fun users => some ((users.getD #[]).push n)
  return index

private def propagateSignatures (index : SignatureUsers) (moved : NameSet) : NameSet := Id.run do
  let mut marked := moved
  let mut pending := moved.toList.toArray
  let mut i := 0
  while i < pending.size do
    let n := pending[i]!
    i := i + 1
    for dependent in index[n]?.getD #[] do
      unless marked.contains dependent do
        marked := marked.insert dependent
        pending := pending.push dependent
  return marked

private partial def linkedClosure (env : Environment) (archive : Std.HashMap Name ConstantInfo)
    (index : SignatureUsers) (root : Name) (forced : NameSet) (nativeFirst : Bool) : IO (Std.HashMap Name ConstantInfo × NameSet) := do
  let (selected, moved) ← closure env archive root forced nativeFirst
  let propagated := propagateSignatures index moved
  if propagated.size == moved.size then return (selected, moved)
  linkedClosure env archive index root propagated nativeFirst

/-- Both filenames are scratch artifacts. The consumer imports this file only after kernel replay. -/
elab "#port_dirichlet_export" : command => do
  let env ← getEnv
  liftIO do
    let some src ← IO.getEnv "DIRICHLET_PARSED" | throw (IO.userError "Missing DIRICHLET_PARSED")
    let some dest ← IO.getEnv "DIRICHLET_MODULE" | throw (IO.userError "Missing DIRICHLET_MODULE")
    let root := ((← IO.getEnv "DIRICHLET_TARGET").getD "LFunction_eq_zero_re").toName
    let mod := ((← IO.getEnv "DIRICHLET_MODULE_NAME").getD "CompactDirichletVerified").toName
    let forced := ((← IO.getEnv "DIRICHLET_ALIASES").getD "").splitOn ","
      |>.filter (· != "") |>.map String.toName
    let data ← readModuleDataParts ((Array.range 32).map fun i => ⟨s!"{src}.{i}"⟩)
    let mut archive : Std.HashMap Name ConstantInfo := {}
    for (part, _) in data do
      for info in part.constants do archive := archive.insert info.name info
    let nativeFirst := (← IO.getEnv "DIRICHLET_NATIVE_FIRST") == some "1"
    let (selected, moved) ← if (← IO.getEnv "DIRICHLET_PROPAGATE") == some "1" then
      linkedClosure env archive (indexSignatureUsers archive) root (.ofList forced) nativeFirst
    else closure env archive root (.ofList forced) nativeFirst
    IO.println s!"{root}: selected {selected.size} declarations; renamed {moved.size}."
    if let some path ← IO.getEnv "DIRICHLET_ALIAS_REPORT" then
      IO.FS.writeFile path (String.intercalate "\n" (moved.toList.map Name.toString))
    let mut declarations : Std.HashMap Name ConstantInfo := {}
    for (_, ci) in selected do
      let ci := changeInfo moved ci
      declarations := declarations.insert ci.name ci
    let checked ← env.toKernelEnv.replay declarations
    let consts := checked.constants.map₂.toList.toArray.map Prod.snd
    unless (checked.find? (rename moved root)).isSome do throw (IO.userError "Missing final root")
    saveModuleData dest mod {
      isModule := false, imports := env.header.imports
      constNames := consts.map ConstantInfo.name, constants := consts
      extraConstNames := #[], entries := #[] }
    IO.println s!"Kernel accepted {consts.size} declarations for {root}."

end DirichletPort
