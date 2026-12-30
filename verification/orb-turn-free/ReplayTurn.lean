/-
Adapted from L37/source437/verification/liu-cylinder/ReplayLiu.lean and
LeanChecker.replayFromImports. Copyright (c) 2023 Kim Morrison.
Authors Kim Morrison and Sebastian Ullrich, Apache-2.0.
This version discovers actual project imports, records the dependency
closure of selected declarations and checks the entire project together.
-/
import LeanChecker
open Lean

def upstream (m : Name) : Bool :=
  [`Init,`Lean,`LeanChecker,`Std,`Lake,`Mathlib,`Batteries,`Aesop,`Qq,`ProofWidgets,
    `ImportGraph,`Plausible,`LeanSearchClient,`Cli].any (·.isPrefixOf m)

def writeGraph (fresh : Std.HashMap Name ConstantInfo) (owner : Std.HashMap Name Name) : IO (Std.HashSet Name) := do
  let mut ids : Std.HashMap Name Nat := {}
  let mut names := #[]
  for (n,_) in fresh do
    ids := ids.insert n names.size
    names := names.push n
  let file ← IO.FS.Handle.mk "supported/graph.tsv" .write
  let mut external : Std.HashSet Name := {}
  let mut skipped := 0
  for n in names do
    let some ci := fresh[n]? | throw <| IO.userError s!"missing declaration {n}"
    let some m := owner[n]? | throw <| IO.userError s!"missing owner {n}"
    let mut deps : Array String := #[]
    for dep in ci.getUsedConstantsAsSet do
      if let some k := ids[dep]? then deps := deps.push (toString k)
      else external := external.insert dep
    let mut signature : Array String := #[]
    for dep in ci.type.getUsedConstantsAsSet do
      if let some k := ids[dep]? then signature := signature.push (toString k)
    let types := String.intercalate "," signature.toList
    let skip := ci.isUnsafe || ci.isPartial
    if skip then skipped := skipped+1
    let edges := String.intercalate "," deps.toList
    file.putStrLn s!"{m}\t{n}\t{ci.isTheorem}\t{skip}\t{edges}\t{types}"
  file.flush
  IO.println s!"GRAPH {names.size} nodes, {skipped} partial or unsafe"
  return external

def blocked (m : Name) : Bool :=
  m.toString.startsWith "OAI." && (m.toString.contains "Tensor" || m.toString.contains "Price")

def forbidden (n : Name) : Bool :=
  [`sorryAx, `OrbArithmetic.price_pair, `OrbArithmetic.price_exists,
    `FieldTarget.OrbMatrixInput.matrix_obstruction, `FieldTarget.OrbPriceInput.local_product,
    `FieldTarget.RootedPrice.obstruction, `FieldTarget.RootedPrice.cannot_buy,
    `PrimeOrb.IntegerWalk.Outside, `PrimeOrb.Direct.separation, `PrimeOrb.Direct.pair].contains n ||
  [`OAI.NumberTheory.Transcendence.Tensor, `OAI.NumberTheory.Transcendence.Schanuel.TensorPrice,
   `OAI.NumberTheory.ExtendedRiemannHypothesis.Price].any (·.isPrefixOf n)

def replayTurn : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  IO.FS.createDirAll "supported"
  let shared := System.FilePath.mk "../../L37/day19/unified20/lib"
  let localDir := System.FilePath.mk "../orb-arithmetic27/.obj"
  let mut imports : Array Import := #[]
  let mut fresh : Std.HashMap Name ConstantInfo := {}
  let mut owner : Std.HashMap Name Name := {}
  let mut names := #[`TurnCheck, `TurnSlack]
  let mut repeats := #[]
  let mut idx := 0
  let mut privateCount := 0
  let mut privateDecls := 0
  let mut desc := #[]
  let mut links := #[]
  while h : idx < names.size do
    let m := names[idx]
    idx := idx+1
    let path ← findOLean m
    let rel := (m.toString.replace "." "/") ++ ".olean"
    if blocked m then throw <| IO.userError s!"unwanted import {m}"
    let extra := System.FilePath.mk "private"
    let isNew ← (extra / rel).pathExists
    let old ← (localDir / rel).pathExists
    let own := isNew || old
    let expected := (if isNew then extra else if old then localDir else shared) / rel
    unless (← IO.FS.realPath path) == (← IO.FS.realPath expected) do
      throw <| IO.userError s!"unexpected path for {m}: {path}"
    let mut files := #[path]
    for level in [OLeanLevel.server, OLeanLevel.private] do
      let more := level.adjustFileName path
      if ← more.pathExists then files := files.push more
    let parts ← readModuleDataParts files
    if hp : parts.size = 0 then throw <| IO.userError "empty module" else
    let data := parts[parts.size-1].1
    for i in parts[0].1.imports do
      links := links.push s!"{m}\t{i.module}"
      if upstream i.module then
        unless imports.any (fun a => a.module == i.module) do imports := imports.push i
      else
        unless names.contains i.module do names := names.push i.module
    if own then
      privateCount := privateCount+1
      privateDecls := privateDecls+data.constants.size
    for n in data.constNames, ci in data.constants do
      if ci.getUsedConstantsAsSet.contains `sorryAx then throw <| IO.userError s!"placeholder in {n}"
      if let .axiomInfo _ := ci then throw <| IO.userError s!"axiom in {n}"
      if let some prev := fresh[n]? then
        unless prev.type == ci.type do throw <| IO.userError s!"incompatible duplicate {n}"
        let prevOwner := owner[n]!
        repeats := repeats.push s!"{prevOwner}\t{m}\t{n}\t{prev.type == ci.type}\t{prev == ci}\t{prev.isTheorem && ci.isTheorem}"
      fresh := fresh.insert n ci
      owner := owner.insert n m
    desc := desc.push s!"{m}\t{own}\t{data.constants.size}"
  IO.FS.writeFile "supported/modules.tsv" (String.intercalate "\n" (desc.qsort (· < ·)).toList ++ "\n")
  IO.FS.writeFile "supported/imports.tsv" (String.intercalate "\n" links.toList ++ "\n")
  IO.println s!"LOCAL_SCOPE {privateCount} modules, {privateDecls} declarations"
  IO.FS.writeFile "supported/repeats.tsv" (String.intercalate "\n" repeats.toList ++ "\n")
  IO.println s!"REPEATED_NAMES {repeats.size}"
  let external ← writeGraph fresh owner
  let (_, state) ← importModulesCore imports |>.run
  let env ← finalizeImport state imports {} 0 false false (isModule := true)
  for m in env.header.moduleNames do
    unless upstream m do throw <| IO.userError s!"unexpected upstream import {m}"
  IO.println s!"UPSTREAM_SHARED {env.header.moduleNames.size} modules"
  let mut outside := #[]
  for n in external do
    unless (env.toKernelEnv.find? n).isSome do
      throw <| IO.userError s!"missing non-project constant {n}"
    outside := outside.push n.toString
  IO.FS.writeFile "supported/external.txt" (String.intercalate "\n" (outside.qsort (· < ·)).toList ++ "\n")
  IO.println s!"UPSTREAM_CONSTANTS {outside.size} referenced directly, all present"
  let mut resident := #[]
  for (n,ci) in fresh do
    if let some base := env.toKernelEnv.find? n then
      unless ci.type == base.type do throw <| IO.userError s!"upstream type mismatch: {n}"
      resident := resident.push n.toString
  IO.FS.writeFile "supported/resident.txt" (String.intercalate "\n" resident.toList ++ "\n")
  let rebuilt ← env.toKernelEnv.replay fresh
  let mut safe := 0
  let mut shared := 0
  for (n,ci) in fresh do
    if !ci.isUnsafe && !ci.isPartial then
      safe := safe+1
      if (env.toKernelEnv.find? n).isSome then shared := shared+1
      let some out := rebuilt.find? n | throw <| IO.userError s!"missing after replay: {n}"
      unless out.type == ci.type do throw <| IO.userError s!"type changed after replay: {n}"
  IO.println s!"KERNEL_REPLAY {names.size} modules, {safe} safe declarations, {shared} already in upstream"
  let targets ← IO.FS.lines "supported/targets.txt"
  let mut todo : Array Name := #[]
  let mut seen : Std.HashSet Name := {}
  for line in targets do
    let n := line.toName
    unless fresh.contains n do throw <| IO.userError s!"unknown project root {n}"
    unless seen.contains n do
      seen := seen.insert n
      todo := todo.push n
  for n in #[`PrimeOrb.Paper.bounded_eq,
      `PrimeOrb.Paper.class_turn,
      `PrimeOrb.Paper.turn_prime,
      `PrimeOrb.Paper.turn_band,
      `PrimeOrb.Paper.one_turn,
      `PrimeOrb.Paper.bad_volume,
      `PrimeOrb.Paper.cellVolumes,
      `PrimeOrb.Paper.volumeMass_eq,
      `PrimeOrb.TurnOwn.moving_parameters,
      `PrimeOrb.TurnMean.uniform_mean,
      `PrimeOrb.TurnMean.uniform_low,
      `PrimeOrb.TurnMean.signed_identity,
      `PrimeOrb.TurnMean.signed_dip,
      `PrimeOrb.TurnSquare.scaled_dip,
      `PrimeOrb.TurnFront.subpower,
      `PrimeOrb.TurnPaint.count_B,
      `PrimeOrb.TurnPaint.volume_paint,
      `PrimeOrb.TurnPaint.receiver_paint,
      `OrbWinding.Price.receiver_shell,
      `OrbWinding.Price.missing_iff_form,
      `OrbWinding.Price.missing_iff_shell,
      `OrbWinding.read_shell,
      `Swap29.projection,
      `PrimeOrb.Volume.kernel_integral,
      `PrimeOrb.TurnLocal.aggregate_iff,
      `PrimeOrb.TurnLocal.signed_iff,
      `PrimeOrb.TurnRaw.improved_dip,
      `PrimeOrb.TurnRays.upper_dip,
      `PrimeOrb.TurnExact.exact_dip,
      `PrimeOrb.TurnShift.shifted_iff,
      `PrimeOrb.TurnShift.shifted_eventually_iff,
      `PrimeOrb.TurnPair.adjacent,
      `PrimeOrb.TurnPair.aggregate_iff,
      `PrimeOrb.TurnFlat.core_gap,
      `PrimeOrb.TurnFlat.dip,
      `PrimeOrb.TurnFlat.two,
      `PrimeOrb.TurnPacking.sparse_iff,
      `PrimeOrb.TurnPacking.aggregate_iff,
      `PrimeOrb.TurnPacking.almost_all_iff,
      `PrimeOrb.TurnSlack.fixed_width,
      `PrimeOrb.TurnSlack.all_bases,
      `PrimeOrb.TurnSlack.all_windows,
      `PrimeOrb.TurnSlack.simultaneous,
      `PrimeOrb.TurnSlack.adaptive,
      `PrimeOrb.TurnSlack.adaptive_square,
      `PrimeOrb.TurnSlack.every_window,
      `PrimeOrb.TurnSlack.aggregate_of_unit] do
    let some c := rebuilt.find? n | throw <| IO.userError s!"missing endpoint {n}"
    unless c.isTheorem && seen.contains n do throw <| IO.userError s!"expected theorem {n}"
    IO.println s!"THEOREM {n}"
  let mut i := 0
  let mut mods : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  let mut proj := 0
  while i < todo.size do
    let n := todo[i]!
    i := i + 1
    let some ci := rebuilt.find? n | throw <| IO.userError s!"missing constant {n}"
    let m ← match owner[n]? with
    | some m => do
      proj := proj + 1
      pure m
    | none => do
      let some k := env.getModuleIdxFor? n | throw <| IO.userError s!"missing owner {n}"
      pure env.header.moduleNames[k]!
    if blocked m || forbidden n then
      throw <| IO.userError s!"excluded dependency {n} in {m}"
    mods := mods.insert m
    if let .axiomInfo _ := ci then
      unless [`propext, `Classical.choice, `Quot.sound].contains n do
        throw <| IO.userError s!"unexpected axiom {n}"
      axioms := axioms.insert n
    for dep in ci.getUsedConstantsAsSet do
      unless seen.contains dep do
        seen := seen.insert dep
        todo := todo.push dep
  IO.FS.writeFile "supported/owners.txt" (String.intercalate "\n" (mods.toList.map toString).mergeSort ++ "\n")
  IO.println s!"AXIOMS {axioms.toList}"
  IO.println s!"CLOSURE {targets.size} roots, {seen.size} declarations, {proj} project declarations, {mods.size} owners, zero missing"
  pure ()
