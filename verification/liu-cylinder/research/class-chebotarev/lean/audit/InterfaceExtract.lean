import RootedPrice

/-! Audit tooling (coordinator only): the interface of the nonTree frontier theorems.
Collects the OpenAI non-theorem constants reachable from the target statements through
definition bodies, constructor and field types (never through proofs). -/

open Lean Elab Command

elab "#interface " ids:ident* : command => do
  let env ← getEnv
  let names := env.allImportedModuleNames
  let modOf (n : Name) : Name :=
    match env.getModuleIdxFor? n with
    | some idx => (names[idx]?).getD `unknown
    | none => `current
  let isOAI (n : Name) : Bool := (`OAI).isPrefixOf (modOf n)
  let mut seen : NameSet := {}
  let mut todo : Array Name := #[]
  for id in ids do
    let some ci := env.find? id.getId | throwError "unknown {id.getId}"
    for c in ci.type.getUsedConstants do todo := todo.push c
  let mut defs : Array String := #[]
  let mut inner : Array String := #[]
  while h : todo.size > 0 do
    let n := todo.back
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | continue
    if !isOAI n then continue
    let m := (modOf n).toString.replace "OAI.NumberTheory.Transcendence." ""
    match ci with
    | .thmInfo _ => inner := inner.push s!"{m} | {n}"
    | _ =>
      let k := match ci with
        | .defnInfo _ => "def" | .inductInfo _ => "type" | .ctorInfo _ => "ctor"
        | .recInfo _ => "rec" | .opaqueInfo _ => "opaque" | .axiomInfo _ => "AXIOM"
        | _ => "other"
      defs := defs.push s!"{m} | {k} | {n}"
      let mut cs := ci.type.getUsedConstants
      match ci with
      | .defnInfo v => cs := cs ++ v.value.getUsedConstants
      | .inductInfo v => cs := cs ++ v.ctors.toArray
      | .ctorInfo v => cs := cs.push v.induct
      | .opaqueInfo v => cs := cs ++ v.value.getUsedConstants
      | _ => pure ()
      for c in cs do
        if !seen.contains c then todo := todo.push c
  let d := defs.qsort (· < ·)
  let i := inner.qsort (· < ·)
  logInfo m!"INTERFACE-DEFS {d.size}\n{String.intercalate "\n" d.toList}"
  logInfo m!"INTERFACE-INNER {i.size}\n{String.intercalate "\n" i.toList}"

#interface OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.mul OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.AsymptoticOrder.buy OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.ShortEntry.int OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.word_induction OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.words_mono OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.AsymptoticOrder.of_prices OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.d_symm OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.AsymptoticSpan.mask OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Obj.exists_rep OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.edge_equiv OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.edge_ne OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.edge_pow OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.iso_of OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.obj_zero OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.power_obj OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.instNoZeroDivisorsObj OAI.NumberTheory.Transcendence.Tensor.Layout.refl OAI.NumberTheory.Transcendence.Tensor.Layout.rel_atom OAI.NumberTheory.Transcendence.Tensor.Layout.rel_prod OAI.NumberTheory.Transcendence.Tensor.Layout.Pure.factor_all OAI.NumberTheory.Transcendence.Tensor.Layout.Pure.pull OAI.NumberTheory.Transcendence.Tensor.Layout.Pure.tmul OAI.NumberTheory.Transcendence.Tensor.Layout.pure_const
