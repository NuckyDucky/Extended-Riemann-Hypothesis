import SectorCover
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.MaskPrice.Kernels

/-! ## Reading both blocks at the price of one sum

Uses the OpenAI math plane and price API, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
noncomputable section
namespace OrbArithmetic.Sectors
open Filter Real NumberField FieldTarget MeasureTheory
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.Extraction
open OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror (reflY reflY_zero reflY_one reflY_symm reflY_reflY reflY_eq)
open scoped Classical RealInnerProductSpace Topology
set_option linter.concreteInstances false
set_option maxRecDepth 5000
set_option maxHeartbeats 950000

attribute [local instance] readKnowledge finiteRead
variable {E : Type} [Finite E] [Nonempty E] {V : View Plane E}
  {q : ℕ} [Fact q.Prime] {G : Type} [AddCommGroup G] [Finite G] {x y : E → G}

lemma free_final (J : ColdPrice (ZMod q)) (kn : V.Knows q x depth) :
    J.center (V ⊔ View.copy finalSite x) = J.center V := by
  have hv : V.Knows q x (Profile.mask (fun _ : Unit => {finalSite})) := by
    apply kn.weaken
    intro P
    rw [Profile.mask_const, Profile.span, Cell.hull_singleton, Cell.profile_apply, Cell.support_seg]
    exact le_rfl
  have h := hv.valid J V id (by rw [View.comap_id]; exact le_sup_left)
  rw [J.readCost_mask,Price.maskCost_single,View.copies_singleton] at h
  exact sub_eq_zero.mp h

lemma free_both (J : ColdPrice (ZMod q)) (hx : V.Knows q x depth)
    (hy : V.Knows q y depth) :
    J.center ((V ⊔ View.copy finalSite x) ⊔ View.copy finalSite y) = J.center V :=
  (free_final J (hy.mono le_sup_left)).trans (free_final J hx)

omit [Nonempty E] in
lemma copy_bits {n : ℕ} (J : ColdPrice (ZMod q)) (c : E → Fin n → Bool) :
    J.center (V ⊔ View.copy finalSite c) ≤ J.center V + n * log 2 / 100 := by
  apply (J.center_sup_le ..).trans
  apply add_le_add le_rfl
  apply (J.center_comap_le (View.atom finalSite (Fin n → Bool)) c).trans
  rw [Price.center_atom,finalSite,norm_smul,norm_axis,
    Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
    Nat.cast_pow,log_pow]
  norm_num
  linarith

#print axioms free_final
#print axioms free_both
#print axioms copy_bits
end OrbArithmetic.Sectors
