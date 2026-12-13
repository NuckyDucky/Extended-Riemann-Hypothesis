import RelativeLayer
import MinimalCompositumScore

/-! # The two nonidentity turns in the degree-24 compositum

The degree-eight commutator field has a fixing subgroup of order three.
After discarding the identity, choosing either remaining element orders
the entire layer as that element and its distinct inverse.
-/

namespace FieldTarget.PrimePairs.RelativeSelector

open MinimalCompositum IntermediateField Finset
open scoped Classical

noncomputable section

abbrev lowerInclusion : CommutatorField →+* Upper :=
  (fixedField (commutator Gal(Upper/ℚ))).val.toRingHom

abbrev Turn := Layer lowerInclusion

theorem turn_card_commutator : Nat.card (commutator Gal(Upper/ℚ)) = 3 := by
  let C := fixedField (commutator Gal(Upper/ℚ))
  have hc : Module.finrank ℚ ↥C = 8 :=
    commutatorEquiv.toLinearEquiv.finrank_eq.trans lower_finrank
  have h := Module.finrank_mul_finrank ℚ ↥C Upper
  rw [hc, upper_finrank] at h
  have hfix : C.fixingSubgroup = commutator Gal(Upper/ℚ) := fixingSubgroup_fixedField _
  rw [← hfix, IsGalois.card_fixingSubgroup_eq_finrank C]
  omega

theorem fixes_lower_iff (g : Gal(Upper/ℚ)) :
    (∀ x, g (lowerInclusion x) = lowerInclusion x) ↔ g ∈ commutator Gal(Upper/ℚ) := by
  conv_rhs =>
    rw [← fixingSubgroup_fixedField (commutator Gal(Upper/ℚ)),
      IntermediateField.mem_fixingSubgroup_iff]
  exact ⟨fun h x hx => h ⟨x,hx⟩, fun h x => h x.val x.property⟩

theorem turn_mem (g : Turn) : g.val ∈ commutator Gal(Upper/ℚ) :=
  (fixes_lower_iff g.val).mp g.property.1

private def turnEquiv : Turn ≃ {g : commutator Gal(Upper/ℚ) // g ≠ 1} where
  toFun g := ⟨⟨g.val, turn_mem g⟩, fun he => g.property.2 (congrArg Subtype.val he)⟩
  invFun g := ⟨g.val.val, (fixes_lower_iff _).mpr g.val.property,
    fun he => g.property (Subtype.ext he)⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem turn_card : Nat.card Turn = 2 := by
  let := Fintype.ofFinite (commutator Gal(Upper/ℚ))
  rw [Nat.card_congr turnEquiv, Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl (fun g : commutator Gal(Upper/ℚ) => g = 1),
    Fintype.card_subtype_eq, ← Nat.card_eq_fintype_card, turn_card_commutator]

theorem turn_nonempty : Nonempty Turn :=
  (Nat.card_pos_iff.mp (show 0 < Nat.card Turn by rw [turn_card]; norm_num)).1

theorem turn_order (g : Turn) : orderOf g.val = 3 := by
  have hd := orderOf_dvd_natCard (⟨g.val, turn_mem g⟩ : commutator Gal(Upper/ℚ))
  rw [Subgroup.orderOf_mk, turn_card_commutator] at hd
  exact ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp hd).resolve_left
    (fun he => g.property.2 (orderOf_eq_one_iff.mp he))

theorem turn_ne_inv (g : Turn) : g.val ≠ g.val⁻¹ := by
  intro h
  have hp : g.val ^ 2 = 1 := by
    rw [pow_two]
    exact (congrArg (fun x => g.val * x) h).trans (mul_inv_cancel _)
  have hd := orderOf_dvd_of_pow_eq_one hp
  rw [turn_order] at hd
  norm_num at hd

def turnInv (g : Turn) : Turn :=
  ⟨g.val⁻¹, (fixes_lower_iff _).mpr ((commutator _).inv_mem (turn_mem g)),
    inv_ne_one.mpr g.property.2⟩

theorem turn_ne_turnInv (g : Turn) : g ≠ turnInv g :=
  fun h => turn_ne_inv g (congrArg Subtype.val h)

theorem turn_univ [Fintype Turn] (g : Turn) :
    (univ : Finset Turn) = {g, turnInv g} := by
  symm
  apply eq_of_subset_of_card_le (subset_univ _)
  rw [card_univ, ← Nat.card_eq_fintype_card, turn_card, card_pair (turn_ne_turnInv g)]

theorem turn_cases (g h : Turn) : h.val = g.val ∨ h.val = g.val⁻¹ := by
  let := Fintype.ofFinite Turn
  have hh : h ∈ ({g, turnInv g} : Finset Turn) := by rw [← turn_univ]; exact mem_univ h
  rw [mem_insert, mem_singleton] at hh
  rcases hh with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem turn_sum [Fintype Turn] {M : Type*} [AddCommMonoid M] (g : Turn) (r : Gal(Upper/ℚ) → M) :
    (∑ h : Turn, r h.val) = r g.val + r g.val⁻¹ := by
  rw [turn_univ g, sum_pair (turn_ne_turnInv g)]
  rfl

end
end FieldTarget.PrimePairs.RelativeSelector

#print axioms FieldTarget.PrimePairs.RelativeSelector.turn_card_commutator
#print axioms FieldTarget.PrimePairs.RelativeSelector.fixes_lower_iff
#print axioms FieldTarget.PrimePairs.RelativeSelector.turn_mem
#print axioms FieldTarget.PrimePairs.RelativeSelector.turn_card
#print axioms FieldTarget.PrimePairs.RelativeSelector.turn_nonempty
#print axioms FieldTarget.PrimePairs.RelativeSelector.turn_order
#print axioms FieldTarget.PrimePairs.RelativeSelector.turn_ne_inv
#print axioms FieldTarget.PrimePairs.RelativeSelector.turn_ne_turnInv
#print axioms FieldTarget.PrimePairs.RelativeSelector.turn_univ
#print axioms FieldTarget.PrimePairs.RelativeSelector.turn_cases
#print axioms FieldTarget.PrimePairs.RelativeSelector.turn_sum
