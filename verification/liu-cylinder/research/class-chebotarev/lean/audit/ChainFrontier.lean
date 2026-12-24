import RootedPrice

/-! # Which OpenAI declarations does the rooted price chain reach?

Audit only (no theorems). Starting from a declaration of `FieldTarget.RootedPrice`, walk
every constant used in types and proofs, descending through project and **[OpenAI]**
modules but not into Mathlib or the Lean core. Report, per OpenAI module, how many
theorems and other declarations are reached, and which project modules are passed through.
Pattern adapted from the clean-room reviewer's `#oai_deps`. -/

open Lean Elab Command

def frontierSkip : List Name := [`Mathlib, `Init, `Std, `Lean, `Batteries, `Aesop, `Qq,
  `ProofWidgets, `Plausible, `LeanSearchClient, `ImportGraph, `Lake]

/-- The OpenAI declarations referenced *directly* by project declarations reachable from
`root` (walking only through project modules, never into OpenAI proofs). -/
elab "#oai_frontier " id:ident : command => do
  let env ← getEnv
  let root := id.getId
  let names := env.allImportedModuleNames
  let modOf (n : Name) : Name :=
    match env.getModuleIdxFor? n with
    | some idx => (names[idx]?).getD `unknown
    | none => `current
  let mut seen : NameSet := {}
  let mut todo : Array Name := #[root]
  let mut front : NameSet := {}
  while h : todo.size > 0 do
    let n := todo.back
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | continue
    let m := modOf n
    if frontierSkip.contains m.getRoot then continue
    if (`OAI).isPrefixOf m then
      front := front.insert n
      continue
    let mut cs := ci.type.getUsedConstants
    match ci with
    | .thmInfo v => cs := cs ++ v.value.getUsedConstants
    | .defnInfo v => cs := cs ++ v.value.getUsedConstants
    | .opaqueInfo v => cs := cs ++ v.value.getUsedConstants
    | _ => pure ()
    for c in cs do
      if !seen.contains c then todo := todo.push c
  let arr := front.toArray.map (fun n =>
    let m := modOf n
    let k := match env.find? n with
      | some (.thmInfo _) => if env.isProjectionFn n then "field" else "thm"
      | some (.defnInfo _) => "def" | some (.inductInfo _) => "type"
      | some (.ctorInfo _) => "ctor" | _ => "other"
    s!"{m.toString.replace "OAI.NumberTheory.Transcendence." ""} | {k} | {n.toString.replace "OAI.NumberTheory.Transcendence." ""}")
  let arr := arr.qsort (· < ·)
  logInfo m!"FRONTIER {root}: {arr.size}\n{String.intercalate "\n" arr.toList}"

#oai_frontier FieldTarget.RootedPrice.cannot_buy
#oai_frontier FieldTarget.RootedPrice.nonTree
#oai_frontier FieldTarget.RootedPrice.laws
