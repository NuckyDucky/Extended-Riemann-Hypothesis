import BitStop
import TransferMargin
import AuditTools
open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let roots := #[``Orbit23.no_low,``Orbit23.low_cost,``Orbit23.fresh_low,``Orbit23.width_limit,``Orbit23.reserve_small,``Orbit23.bit_stop,``Orbit23.single_price,``Orbit23.single_excludes,``Orbit23.square_margin,``Orbit23.needs_split,``Orbit23.scalar_same]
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
