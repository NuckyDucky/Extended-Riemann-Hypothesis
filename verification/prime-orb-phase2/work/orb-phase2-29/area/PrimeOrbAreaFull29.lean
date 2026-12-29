import PrimeOrbAreaMatrix29
import PrimeOrbEnergy29

/-!
# All of the elementary signed-area inputs used by the energy price pair

The list below was traced from the archived joined comparison, then checked in
the local environment. This is a second route, separate from AreaReplay.

The consumer proofs are adapted from OpenAI math, Tensor/Diagonal, Apache-2.0
(0a7d702ba75db81ba09de7600adeefcd637588c1) and the local Prime Orb proofs.
Every affected theorem and definition is checked again by the kernel. Types
as well as values must be adapted where a new slab enters the type.
-/
namespace PrimeOrb.AreaFull
open Lean
set_option maxRecDepth 6500

private def d (n : Name) : Name :=
  `OAI.NumberTheory.Transcendence.Tensor.Diagonal ++ n
private def aux (m n : Name) : Name := mkPrivateNameCore (d m) (d n)

/-- The old inputs and their matching new proofs. -/
def inputs : List (Name × Name) := [
  (d `Map.area_append_closed, ``PrimeOrb.SignedArea.cut),
  (d `Map.area_cons_zero, ``PrimeOrb.SignedArea.prepend),
  (d `Map.area_singleton, ``PrimeOrb.SignedArea.single),
  (d `Map.area_cons, ``PrimeOrb.SignedArea.step),
  (d `Map.area_cons_closed, ``PrimeOrb.SignedArea.close),
  (d `Map.area_append, ``PrimeOrb.SignedArea.fold),
  (d `Map.area_cycle, ``PrimeOrb.SignedArea.rotate),
  (d `Map.area_reverse, ``PrimeOrb.SignedArea.reverse),
  (d `Map.wedge_zero, ``PrimeOrb.SignedArea.zeroWedge),
  (d `Map.area_concat_zero, ``PrimeOrb.SignedArea.append),
  (d `Map.area_map_neg, ``PrimeOrb.SignedArea.negative),
  (d `Map.area_map_ite_filter, ``PrimeOrb.SignedArea.mask),
  (d `Map.area_replicate_zero, ``PrimeOrb.SignedArea.zeros),
  (aux `PatchNetwork `Patch.Network.Joint.area_subst, ``PrimeOrb.SignedArea.graft)]

/-- In dependency order. The private auxiliary proofs and three definitions
occur on actual paths to area lemmas. -/
def consumers : List Name := [
  aux `DiskRouting `Map.Route.Partial.rotate,
  aux `DiskRouting `Map.Route.Partial.front,
  aux `DiskRouting `Map.Route.Partial.insert,
  aux `DiskRouting `Map.Route.partial_univ,
  d `Map.exists_routing,
  d `Map.Minor.contraction,
  aux `DiskRouting `Map.Minor.area_axis,
  aux `DiskRouting `Map.Minor.row_push,
  aux `DiskRouting `Map.Minor.RowOk.skip,
  aux `DiskRouting `Map.Minor.rows._f,
  aux `DiskRouting `Map.Minor.rows,
  aux `DiskRouting `Map.Minor.slot_bound,
  d `Map.Minor.length_bound,
  d `SparseGenus.assemblyStep,
  d `Map.Disk.closed,
  d `Map.Disk.limited,
  d `Map.Panel.limited,
  d `Map.Panel.sparse,
  d `Grammar.CutDeck.Exhibit.bound,
  d `Grammar.Step.arity,
  d `Grammar.Step.bound_next,
  d `Grammar.Step.bounds,
  d `Grammar.Step.budgeted,
  d `Grammar.Step.data_count,
  d `Grammar.Step.fiber,
  d `Grammar.Step.near,
  `PrimeOrb.Flex.Path.advance,
  `PrimeOrb.Flex.Path.compress,
  aux `DiskEuler `Map.Euler.area_aux,
  d `Map.Euler.area_formula,
  d `Map.Euler.Net.totalFormula,
  d `Map.Euler.Net.outerFormula,
  d `Map.Euler.Net.integrated_area,
  d `Map.Euler.Net.integrate,
  d `Map.Euler.Net.disk_iff,
  d `Map.Euler.Net.criterion,
  d `Map.Euler.Net.criterion_runs,
  aux `DiskPanel `PanelChecker.criterion,
  aux `DiskPanel `PanelChecker.verify,
  aux `DiskPanel `PanelChecker.fill_sound,
  aux `DiskPanel `PanelChecker.cert._proof_3,
  aux `DiskPanel `PanelChecker.cert._proof_2,
  aux `DiskPanel `PanelChecker.cert,
  d `HasPanelCert.assemblyStep,
  d `HasOpenLift.assemblyStep,
  aux `DiskCable `Scale.blocks_aux,
  aux `DiskCable `Scale.blocks,
  aux `DiskCable `Scale.area_rev_neg,
  d `Scale.joinCables_limited,
  d `Bus.Run.neat,
  d `Bus.correct,
  `PrimeOrb.Wide.near,
  aux `DSLGrid `LoomGrid.area_prefix,
  aux `DSLGrid `LoomGrid.cell_glue,
  aux `DSLGrid `LoomGrid.row_sweep,
  aux `DSLGrid `LoomGrid.disk,
  aux `DSLGrid `LoomGrid.panel,
  aux `DSLGrid `LoomGrid.slab._proof_2,
  aux `DSLGrid `LoomGrid.slab,
  aux `DSLGrid `LoomGrid.small,
  aux `DSLGrid `LoomGrid.term_run,
  aux `DSLGrid `LoomGrid.weight_run,
  aux `DSLGrid `LoomGrid.value,
  d `Codec.Fast.slab,
  aux `PhaseA `PhaseA.host_slab,
  `PrimeOrb.Wide.first,
  `PrimeOrb.Slots.slabs,
  `PrimeOrb.Slots.second,
  `PrimeOrb.Slots.pointwise,
  `PrimeOrb.Slots.contradiction,
  `PrimeOrb.Slots.windows,
  d `Patch.Node.good,
  aux `PatchDecoder `Patch.Decoder.finish._proof_1_2,
  d `Patch.Network.Joint.disk,
  d `Patch.Network.Joint.good,
  d `Patch.Decoder.finish,
  d `Patch.Thin.expand,
  d `Patch.Decoder.leaf,
  d `Patch.Thin.leaf,
  d `Patch.Decoder.fork,
  d `Patch.Thin.fork,
  d `Patch.thin_wide,
  aux `PatchFinish `Patch.edge_expansion,
  aux `PatchFinish `Patch.Polygon.Approx.exact_expansion,
  d `Patch.Polygon.Approx.of_thin,
  d `Patch.thin_noncrossing,
  d `Patch.Polygon.Small.thin,
  `PrimeOrb.Descent.descend_by_energy,
  `PrimeOrb.Descent.straighten_by_energy,
  `PrimeOrb.Descent.failed_patch_by_energy,
  `PrimeOrb.Dense.fixed_by_energy,
  `PrimeOrb.Dense.intervals_by_energy,
  `PrimeOrb.Direct.separation_by_energy,
  `PrimeOrb.Direct.failure_by_energy,
  `PrimeOrb.Direct.pair_by_energy]

def destination (x : Name) : Name :=
  `PrimeOrb.AreaFull.Changed ++ privateToUserName x

private def redirect (changes : Std.HashMap Name Name) (e : Expr) : Expr :=
  e.replace fun
    | .const c us => (changes.get? c).map (.const · us)
    | _ => none

set_option maxHeartbeats 18000000 in
run_cmd do
  let mut changes : Std.HashMap Name Name := {}
  for (x,y) in inputs do
    let .thmInfo a ← getConstInfo x | throwError "expected an input theorem {x}"
    let .thmInfo b ← getConstInfo y | throwError "expected a replacement theorem {y}"
    unless a.levelParams.isEmpty && b.levelParams.isEmpty do throwError "unexpected universes"
    unless ← Elab.Command.liftTermElabM <| Meta.isDefEq a.type b.type do
      throwError "incompatible theorems {x} and {y}"
    changes := changes.insert x y
  let mut defs := 0
  for x in consumers do
    let name := destination x
    let repl := redirect changes
    let info ← getConstInfo x
    let type := repl info.type
    match info with
    | .thmInfo a =>
      let value := repl a.value
      if type == a.type && value == a.value then throwError "no change in {x}"
      Elab.Command.liftCoreM <| addDecl <| .thmDecl { a with name, all := [name], type, value }
    | .defnInfo a =>
      if info.isUnsafe || info.isPartial then throwError "unsupported definition {x}"
      let value := repl a.value
      if type == a.type && value == a.value then throwError "no change in {x}"
      Elab.Command.liftCoreM <| addDecl <| .defnDecl { a with name, all := [name], type, value }
      defs := defs + 1
    | _ => throwError "unexpected declaration {x}"
    changes := changes.insert x name
  logInfo m!"{inputs.length} inputs replaced, {consumers.length - defs} theorem proofs and {defs} definitions rechecked"

theorem pair : type_of% (@OrbArithmetic.price_pair) :=
  @PrimeOrb.AreaFull.Changed.PrimeOrb.Direct.pair_by_energy

end PrimeOrb.AreaFull

#print axioms PrimeOrb.AreaFull.pair
