import OrientationTest
import OrientationJoint
import AuditTools
open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let roots := #[``Plane23.Signed.cyclic_separation, ``Plane23.Signed.shared, ``Plane23.Signed.reverse, ``Plane23.Signed.only_two, ``Plane23.Signed.size_two, ``HiddenRange.ranked, ``HiddenRange.drop_one, ``HiddenRange.binary, ``Mirror23.exact_cone, ``Mirror23.small_loss, ``Mirror23.triangle, ``Mirror23.bracket, ``Mirror23.tip_mem, ``Mirror23.conditional_code, ``Mirror23.pair_code, ``Mirror23.capacity, ``Mirror23.rich_fiber, ``Mirror23.lanes, ``Mirror23.all_digits, ``Mirror23.binary_excluded, ``Mirror23.after_read, ``Mirror23.partial_price, ``Orbit23.code_bound, ``Orbit23.alphabet_bound, ``Orbit23.large_signal, ``Orbit23.packed_card, ``Orbit23.fresh_pack, ``Orbit23.after_residue, ``Orbit23.exact_hidden, ``Orbit23.sign_price, ``Orbit23.sourced, ``Orbit23.ordered_witness, ``Orbit23.colocated, ``Orbit23.ordered_gain, ``Mirror23.with_aux, ``Mirror23.compare, ``Mirror23.sufficient]
  for name in roots do
    let used := (CheckedWalk.walk env #[name]).toList
    let mut ax := #[]
    let mut lines := #[]
    for n in used do
      if let some (.axiomInfo _) := env.find? n then ax := ax.push n
      let modName := match env.getModuleIdxFor? n with
        | some i => toString (env.header.moduleNames[i.toNat]!)
        | none => "(local)"
      unless ["Mathlib","Init","Lean","Std","Batteries","Aesop","Qq","Plausible"].any
          (fun s => modName.startsWith s) do
        lines := lines.push s!"{modName}\t{n}"
    unless ax.all (fun n => [`propext,`Classical.choice,`Quot.sound].contains n) do
      throwError "unexpected axiom {ax}"
    IO.FS.writeFile (toString name ++ ".tsv") (String.intercalate "\n" lines.toList)
    logInfo m!"{name}: {used.length} constants, {lines.size} project names, {ax}"
