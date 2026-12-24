import OAI.NumberTheory.Transcendence.Tensor.Diagonal.Final
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.HostSimulate
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchFinish
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.GrammarStep
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseA
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseBOutput
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskRouting
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorMeso
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorNumeric
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorTree
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskPanel
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorConstruction

/-! # Audit: which OpenAI modules does OpenAI's own proof of `NoCrossing` reach?

Audit only, for comparison (not part of any formalization and not in CI). It assembles
**[OpenAI]**'s `NoCrossing` from its five ingredients and three instances, then walks the
proof with the same walker as `ChainDeps.lean`. -/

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


theorem noCrossing_assembled : OAI.NumberTheory.Transcendence.Tensor.Diagonal.NoCrossing :=
  haveI : OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasSeparator := OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasSeparator.assemblyStep
  haveI : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Numeric := OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Numeric.assemblyStep
  haveI : OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasNames := OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasNames.assemblyStep
  haveI : OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasPanelCert := OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasPanelCert.assemblyStep
  haveI : OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasOpenLift := OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasOpenLift.assemblyStep
  haveI : OAI.NumberTheory.Transcendence.Tensor.Diagonal.SparseGenus := OAI.NumberTheory.Transcendence.Tensor.Diagonal.SparseGenus.assemblyStep
  haveI : OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasMeso := OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasMeso.assemblyStep
  OAI.NumberTheory.Transcendence.Tensor.Diagonal.NoCrossing.assemblyStep OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.assemblyStep OAI.NumberTheory.Transcendence.Tensor.Diagonal.CrossingImpliesPatch.assemblyStep
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchImpliesCompression.assemblyStep OAI.NumberTheory.Transcendence.Tensor.Diagonal.CompressionImpliesPhaseA.assemblyStep
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.assemblyStep

#print axioms noCrossing_assembled
#chain_deps noCrossing_assembled
