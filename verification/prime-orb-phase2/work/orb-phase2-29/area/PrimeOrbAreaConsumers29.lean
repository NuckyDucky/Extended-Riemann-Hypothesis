import PrimeOrbEnergy29
import PrimeOrbSignedArea29
import Batteries.Tactic.OpenPrivate

/-!
# Changing the signed area supplier inside the price argument

Theorems are replayed from the imported proof terms, with the indicated changes.
Sources include OpenAI math, Tensor/Diagonal, Apache-2.0 (0a7d702ba75db81ba09de7600adeefcd637588c1),
and the local Prime Orb energy and Slots proofs. The archived proofs are used as
templates. Every result below passes through Lean's ordinary theorem checker.
-/
namespace PrimeOrb.AreaReplay
open OAI.NumberTheory.Transcendence.Tensor.Diagonal
open private Map.Route.Partial.insert Map.Route.partial_univ
  from OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskRouting
open private Patch.Network.Joint.area_subst
  from OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchNetwork
open private Patch.Polygon.Approx.exact_expansion Patch.edge_expansion
  from OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchFinish
set_option maxHeartbeats 2000000
set_option maxRecDepth 6500

section
open Lean Elab Tactic
/-- Recheck an existing monomorphic proof with new proofs of the same inputs. -/
elab "replayProof " orig:ident " replacing " "[" olds:ident,* "]" " with " "[" news:ident,* "]" : tactic => do
  let n ← realizeGlobalConstNoOverloadWithInfo orig
  let .thmInfo t ← getConstInfo n | throwError "expected a theorem"
  unless t.levelParams.isEmpty do throwError "unexpected universes"
  let resolve (i : TSyntax `ident) : TacticM Name := do realizeGlobalConstNoOverloadWithInfo i
  let xs ← olds.getElems.mapM resolve
  let ys ← news.getElems.mapM resolve
  unless xs.size == ys.size && !xs.isEmpty do throwError "invalid substitution"
  let mut changes : Std.HashMap Name Name := {}
  for x in xs, y in ys do
    let .thmInfo a ← getConstInfo x | throwError "expected an input theorem"
    let .thmInfo b ← getConstInfo y | throwError "expected a replacement theorem"
    unless a.levelParams.isEmpty && b.levelParams.isEmpty && (← Meta.isDefEq a.type b.type) do
      throwError "incompatible theorem {x} and {y}"
    unless t.value.getUsedConstants.contains x do throwError "missing reference to {x}"
    changes := changes.insert x y
  let e := t.value.replace fun
    | .const c us => (changes.get? c).map (.const · us)
    | _ => none
  for x in xs, y in ys do
    unless e.getUsedConstants.contains y && !e.getUsedConstants.contains x do
      throwError "failed to change {x} into {y}"
  closeMainGoalUsing `replayProof fun _ _ => pure e
end

example : type_of% (@Map.area_cons_closed) := @SignedArea.close

theorem routeInsert : type_of% (@Map.Route.Partial.insert) := by
  replayProof Map.Route.Partial.insert
    replacing [Map.area_cons_closed] with [SignedArea.close]

theorem routeAll : type_of% (@Map.Route.partial_univ) := by
  replayProof Map.Route.partial_univ
    replacing [Map.Route.Partial.insert] with [routeInsert]

theorem route : type_of% (@Map.exists_routing) := by
  replayProof Map.exists_routing
    replacing [Map.Route.partial_univ] with [routeAll]

theorem contract : type_of% (@Map.Minor.contraction) := by
  replayProof Map.Minor.contraction
    replacing [Map.exists_routing] with [route]

theorem sparse : type_of% (@SparseGenus.assemblyStep) := by
  replayProof SparseGenus.assemblyStep
    replacing [Map.Minor.contraction] with [contract]

theorem openLift : type_of% (@HasOpenLift.assemblyStep) := by
  replayProof HasOpenLift.assemblyStep
    replacing [Map.exists_routing] with [route]

theorem pointwise : type_of% (@PrimeOrb.Slots.pointwise) := by
  replayProof PrimeOrb.Slots.pointwise
    replacing [SparseGenus.assemblyStep] with [sparse]

theorem slotsContradiction : type_of% (@PrimeOrb.Slots.contradiction) := by
  replayProof PrimeOrb.Slots.contradiction
    replacing [SparseGenus.assemblyStep, HasOpenLift.assemblyStep, PrimeOrb.Slots.pointwise] with [sparse, openLift, pointwise]

theorem windows : type_of% (@PrimeOrb.Slots.windows) := by
  replayProof PrimeOrb.Slots.windows
    replacing [PrimeOrb.Slots.contradiction] with [slotsContradiction]

theorem splice : type_of% (@Patch.Network.Joint.area_subst) := @SignedArea.graft

theorem disk : type_of% (@Patch.Network.Joint.disk) := by
  replayProof Patch.Network.Joint.disk
    replacing [Patch.Network.Joint.area_subst] with [splice]

theorem good : type_of% (@Patch.Network.Joint.good) := by
  replayProof Patch.Network.Joint.good
    replacing [Patch.Network.Joint.disk] with [disk]

theorem finish : type_of% (@Patch.Decoder.finish) := by
  replayProof Patch.Decoder.finish
    replacing [Patch.Network.Joint.good] with [good]

theorem expand : type_of% (@Patch.Thin.expand) := by
  replayProof Patch.Thin.expand
    replacing [Patch.Decoder.finish] with [finish]

theorem decoderFork : type_of% (@Patch.Decoder.fork) := by
  replayProof Patch.Decoder.fork
    replacing [Patch.Network.Joint.good] with [good]

theorem thinFork : type_of% (@Patch.Thin.fork) := by
  replayProof Patch.Thin.fork
    replacing [Patch.Decoder.fork] with [decoderFork]

theorem wide : type_of% (@Patch.thin_wide) := by
  replayProof Patch.thin_wide
    replacing [Patch.Thin.fork] with [thinFork]

theorem edgeExpansion : type_of% (@Patch.edge_expansion) := by
  replayProof Patch.edge_expansion
    replacing [Patch.Thin.expand, Patch.thin_wide] with [expand, wide]

theorem exactExpansion : type_of% (@Patch.Polygon.Approx.exact_expansion) := by
  replayProof Patch.Polygon.Approx.exact_expansion
    replacing [Patch.edge_expansion] with [edgeExpansion]

theorem approx : type_of% (@Patch.Polygon.Approx.of_thin) := by
  replayProof Patch.Polygon.Approx.of_thin
    replacing [Patch.Thin.expand] with [expand]

theorem noncrossing : type_of% (@Patch.thin_noncrossing) := by
  replayProof Patch.thin_noncrossing
    replacing [Patch.Thin.fork] with [thinFork]

theorem small : type_of% (@Patch.Polygon.Small.thin) := by
  replayProof Patch.Polygon.Small.thin
    replacing [Patch.thin_noncrossing] with [noncrossing]

theorem descend : type_of% (@PrimeOrb.Descent.descend_by_energy) := by
  replayProof PrimeOrb.Descent.descend_by_energy
    replacing [Patch.Polygon.Approx.of_thin, Patch.Polygon.Small.thin] with [approx, small]

theorem straighten : type_of% (@PrimeOrb.Descent.straighten_by_energy) := by
  replayProof PrimeOrb.Descent.straighten_by_energy
    replacing [PrimeOrb.Descent.descend_by_energy] with [descend]

theorem failedPatch : type_of% (@PrimeOrb.Descent.failed_patch_by_energy) := by
  replayProof PrimeOrb.Descent.failed_patch_by_energy
    replacing [Patch.Polygon.Approx.exact_expansion, PrimeOrb.Descent.straighten_by_energy] with [exactExpansion, straighten]

theorem fixed : type_of% (@PrimeOrb.Dense.fixed_by_energy) := by
  replayProof PrimeOrb.Dense.fixed_by_energy
    replacing [PrimeOrb.Slots.windows, PrimeOrb.Descent.failed_patch_by_energy] with [windows, failedPatch]

theorem intervals : type_of% (@PrimeOrb.Dense.intervals_by_energy) := by
  replayProof PrimeOrb.Dense.intervals_by_energy
    replacing [PrimeOrb.Dense.fixed_by_energy] with [fixed]

theorem separation : type_of% (@PrimeOrb.Direct.separation_by_energy) := by
  replayProof PrimeOrb.Direct.separation_by_energy
    replacing [PrimeOrb.Dense.intervals_by_energy] with [intervals]

theorem failure : type_of% (@PrimeOrb.Direct.failure_by_energy) := by
  replayProof PrimeOrb.Direct.failure_by_energy
    replacing [PrimeOrb.Direct.separation_by_energy] with [separation]

theorem pair : type_of% (@PrimeOrb.Direct.pair_by_energy) := by
  replayProof PrimeOrb.Direct.pair_by_energy
    replacing [PrimeOrb.Direct.failure_by_energy] with [failure]

example : type_of% (@OrbArithmetic.price_pair) := @pair

end PrimeOrb.AreaReplay

#print axioms PrimeOrb.AreaReplay.route
#print axioms PrimeOrb.AreaReplay.windows
#print axioms PrimeOrb.AreaReplay.splice
#print axioms PrimeOrb.AreaReplay.disk
#print axioms PrimeOrb.AreaReplay.exactExpansion
#print axioms PrimeOrb.AreaReplay.failedPatch
#print axioms PrimeOrb.AreaReplay.pair
