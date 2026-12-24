import RootedPrice

/-! # Which OpenAI declarations does the rooted price chain reach?

Audit only (no theorems). Starting from a declaration of `FieldTarget.RootedPrice`, walk
every constant used in types and proofs, descending through project and **[OpenAI]**
modules but not into Mathlib or the Lean core. Report, per OpenAI module, how many
theorems and other declarations are reached, and which project modules are passed through.
Pattern adapted from the clean-room reviewer's `#oai_deps`. -/

open Lean Elab Command

def chainSkip : List Name := [`Mathlib, `Init, `Std, `Lean, `Batteries, `Aesop, `Qq,
  `ProofWidgets, `Plausible, `LeanSearchClient, `ImportGraph, `Lake]

elab "#chain_deps " id:ident : command => do
  let env ← getEnv
  let root := id.getId
  let names := env.allImportedModuleNames
  let modOf (n : Name) : Name :=
    match env.getModuleIdxFor? n with
    | some idx => (names[idx]?).getD `unknown
    | none => `current
  let mut seen : NameSet := {}
  let mut todo : Array Name := #[root]
  let mut counts : Std.HashMap Name (Nat × Nat) := {}
  let mut other : Std.HashMap Name Nat := {}
  while h : todo.size > 0 do
    let n := todo.back
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | continue
    let m := modOf n
    if chainSkip.contains m.getRoot then continue
    if (`OAI).isPrefixOf m then
      let (t, d) := counts.getD m (0, 0)
      counts := counts.insert m (if ci matches .thmInfo _ then (t + 1, d) else (t, d + 1))
    else
      other := other.insert m (other.getD m 0 + 1)
    let mut cs := ci.type.getUsedConstants
    match ci with
    | .thmInfo v => cs := cs ++ v.value.getUsedConstants
    | .defnInfo v => cs := cs ++ v.value.getUsedConstants
    | .opaqueInfo v => cs := cs ++ v.value.getUsedConstants
    | _ => pure ()
    for c in cs do
      if !seen.contains c then todo := todo.push c
  let arr := counts.toArray.qsort (fun a b => a.1.toString < b.1.toString)
  let tot := arr.foldl (fun acc x => acc + x.2.1) 0
  let lines := arr.map fun (m, t, d) => s!"  {m}: theorems {t}, other {d}"
  let oarr := other.toArray.qsort (fun a b => a.1.toString < b.1.toString)
  let olines := oarr.map fun (m, k) => s!"  {m}: {k}"
  logInfo m!"ROOT {root}: OpenAI modules {arr.size}, OpenAI theorems {tot}\n{String.intercalate "\n" lines.toList}\nPROJECT MODULES PASSED THROUGH:\n{String.intercalate "\n" olines.toList}"

#chain_deps FieldTarget.RootedPrice.cannot_buy
#chain_deps FieldTarget.RootedPrice.nonTree
#chain_deps FieldTarget.RootedPrice.plane
#chain_deps FieldTarget.RootedPrice.obstruction
#chain_deps FieldTarget.RootedPrice.laws
