  let redirects : Array (Name × Name) := #[__PRIOR__]
  let original := System.FilePath.mk "../../L37/day19/unified20/lib"
  let privateDir := System.FilePath.mk "private"
  let upstream (m : Name) : Bool :=
    [`Init,`Lean,`LeanChecker,`Std,`Lake,`Mathlib,`Batteries,`Aesop,`Qq,`ProofWidgets,
      `ImportGraph,`Plausible,`LeanSearchClient,`Cli].any (·.isPrefixOf m)
  let mut queue := imports
  let mut idx := 0
  let mut visited : Std.HashSet Name := {}
  let mut base : Array Import := #[]
  let mut inherited : Std.HashMap Name ConstantInfo := {}
  while h : idx < queue.size do
    let i := queue[idx]
    idx := idx + 1
    if upstream i.module then
      unless base.any (fun a => a.module == i.module) do base := base.push i
      continue
    let mut m := i.module
    for (oldName,newName) in redirects do
      if m == oldName then m := newName
    if visited.contains m then continue
    visited := visited.insert m
    if m == removed || m == `__SUPPLY__ then throw <| IO.userError s!"circular import {m}"
    let path ← findOLean m
    let patched := #[__PRIVATE__].contains m
    let dir := if patched then privateDir else original
    let rel := (m.toString.replace "." "/") ++ ".olean"
    unless (← IO.FS.realPath path) == (← IO.FS.realPath (dir / rel)) do
      throw <| IO.userError s!"unexpected path for {m}: {path}"
    let (children,decls) ← objectsAt path
    queue := queue ++ children
    IO.println s!"ANCESTOR {m}"
    for ci in decls do
      if ci.getUsedConstantsAsSet.contains `sorryAx then throw <| IO.userError s!"placeholder {ci.name}"
      if let .axiomInfo _ := ci then throw <| IO.userError s!"axiom {ci.name}"
      if let some prev := inherited[ci.name]? then
        unless prev == ci && prev.isTheorem do throw <| IO.userError s!"ancestor conflict {ci.name}"
      inherited := inherited.insert ci.name ci
  let (_,state) ← importModulesCore base |>.run
  let env ← finalizeImport state base {} 0 false false (isModule := true)
  for m in env.header.moduleNames do
    unless upstream m do throw <| IO.userError s!"unexpected base {m}"
  let env0 ← env.toKernelEnv.replay inherited
  let mut ancestorCount := 0
  for (n,ci) in inherited do
    if ci.isUnsafe || ci.isPartial then continue
    let some c := env0.find? n | throw <| IO.userError s!"missing ancestor {n}"
    unless c.type == ci.type do throw <| IO.userError s!"ancestor drift {n}"
    ancestorCount := ancestorCount+1
  IO.println s!"ANCESTOR_REPLAY {visited.size} modules, {ancestorCount} safe declarations"
