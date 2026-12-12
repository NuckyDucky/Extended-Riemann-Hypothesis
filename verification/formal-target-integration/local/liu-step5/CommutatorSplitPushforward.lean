import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.Index
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring

namespace FieldTarget

open Finset
open scoped Classical

noncomputable section

/-- The degree-weighted split-prime coefficient, with the lower-field term first. -/
def commutatorSplitCoefficient (G : Type*) [Group G] (g : G) : ℚ :=
  (if g ∈ commutator G then ((commutator G).index : ℚ) else 0) -
    (if g = 1 then (Nat.card G : ℚ) else 0)

private theorem commutator_restriction_surjective {G H : Type*} [Group G] [Group H]
    (f : G →* H) (hf : Function.Surjective f) :
    ∃ fD : commutator G →* commutator H,
      Function.Surjective fD ∧ ∀ g, (fD g : H) = f (g : G) := by
  have hmap := map_commutator_of_surjective hf
  let fD := (f.comp (commutator G).subtype).codRestrict (commutator H) (fun g ↦ by
    rw [← hmap]
    exact Subgroup.mem_map_of_mem f g.property)
  refine ⟨fD, ?_, fun _ ↦ rfl⟩
  intro h
  have hh : (h : H) ∈ (commutator G).map f := by rw [hmap]; exact h.property
  obtain ⟨g, hg, he⟩ := Subgroup.mem_map.mp hh
  exact ⟨⟨g, hg⟩, Subtype.ext he⟩

private theorem card_surjective_fiber {G H : Type*} [Group G] [Group H] [Fintype G]
    (f : G →* H) (hf : Function.Surjective f) (h : H) :
    (univ.filter (fun g : G ↦ f g = h)).card = Nat.card f.ker := by
  rw [MonoidHom.card_fiber_eq_of_mem_range f (hf h) (hf 1), ← Fintype.card_subtype]
  exact Nat.card_eq_fintype_card.symm

/-- Summing over a restriction fiber multiplies the quotient coefficient by the kernel size. -/
theorem sum_commutatorSplitCoefficient_fiber {G H : Type*} [Group G] [Group H]
    [Fintype G] [Finite H] (f : G →* H) (hf : Function.Surjective f) (h : H) :
    (∑ g ∈ univ.filter (fun g : G ↦ f g = h), commutatorSplitCoefficient G g) =
      (Nat.card f.ker : ℚ) * commutatorSplitCoefficient H h := by
  obtain ⟨fD, hfD, hval⟩ := commutator_restriction_surjective f hf
  have hfull := Subgroup.card_ker_mul_card_of_surjective hf
  have hderived := Subgroup.card_ker_mul_card_of_surjective hfD
  have hindex :
      (commutator G).index * Nat.card fD.ker = Nat.card f.ker * (commutator H).index := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := commutator H))
    calc
      _ = (commutator G).index * Nat.card (commutator G) := by rw [mul_assoc, hderived]
      _ = Nat.card G := Subgroup.index_mul_card _
      _ = Nat.card f.ker * Nat.card H := hfull.symm
      _ = _ := by rw [mul_assoc, Subgroup.index_mul_card]
  let s := univ.filter (fun g : G ↦ f g = h)
  have hcard : (s.filter (· ∈ commutator G)).card =
      if h ∈ commutator H then Nat.card fD.ker else 0 := by
    by_cases hh : h ∈ commutator H
    · rw [ite_eq_left hh]
      let hD : commutator H := ⟨h, hh⟩
      calc
        _ = (univ.filter (fun g : commutator G ↦ fD g = hD)).card := by
          dsimp only [s]
          rw [filter_filter, ← Fintype.card_subtype, ← Fintype.card_subtype]
          apply Fintype.card_congr
          exact {
            toFun := fun g ↦ ⟨⟨g.val, g.property.2⟩,
              Subtype.ext ((hval ⟨g.val, g.property.2⟩).trans g.property.1)⟩
            invFun := fun g ↦ ⟨g.val.val,
              (hval g.val).symm.trans (congrArg Subtype.val g.property), g.val.property⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        _ = Nat.card fD.ker := by
          have hFiber := card_surjective_fiber fD hfD hD
          rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card] at hFiber ⊢
          exact hFiber
    · rw [ite_eq_right hh, card_eq_zero]
      apply eq_empty_iff_forall_notMem.mpr
      intro g hg
      have hgD : g ∈ commutator G := (mem_filter.mp hg).2
      have hfg : f g = h := (mem_filter.mp (mem_filter.mp hg).1).2
      exact hh (hfg ▸ ((hval ⟨g, hgD⟩) ▸ (fD ⟨g, hgD⟩).property))
  have hsumD : (∑ g ∈ s, if g ∈ commutator G then ((commutator G).index : ℚ) else 0) =
      if h ∈ commutator H then (Nat.card f.ker : ℚ) * (commutator H).index else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    rw [hcard]
    push_cast
    split
    · rw [mul_comm]
      exact_mod_cast hindex
    · simp
  have hsumId : (∑ g ∈ s, if g = 1 then (Nat.card G : ℚ) else 0) =
      if h = 1 then (Nat.card f.ker : ℚ) * Nat.card H else 0 := by
    rw [sum_ite_eq']
    simp only [s, mem_filter, mem_univ, true_and, map_one, eq_comm (a := (1 : H))]
    exact_mod_cast (show (if h = 1 then Nat.card G else 0) =
      if h = 1 then Nat.card f.ker * Nat.card H else 0 by rw [hfull])
  change (∑ g ∈ s, commutatorSplitCoefficient G g) = _
  simp only [commutatorSplitCoefficient, sum_sub_distrib, hsumD, hsumId, mul_sub]
  split_ifs <;> ring

/-- A uniform finite-group fiber average is exactly the coefficient in the quotient. -/
theorem average_commutatorSplitCoefficient_fiber {G H : Type*} [Group G] [Group H]
    [Fintype G] [Finite H] (f : G →* H) (hf : Function.Surjective f) (h : H) :
    (∑ g ∈ univ.filter (fun g : G ↦ f g = h), commutatorSplitCoefficient G g) /
      ((univ.filter (fun g : G ↦ f g = h)).card : ℚ) = commutatorSplitCoefficient H h := by
  have hn : (Nat.card f.ker : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [card_surjective_fiber f hf h, sum_commutatorSplitCoefficient_fiber f hf h, div_eq_iff hn, mul_comm]

/-- The difference from the quotient coefficient has zero sum on each restriction fiber. -/
theorem sum_commutatorSplitCoefficient_fiber_correction_eq_zero {G H : Type*} [Group G] [Group H]
    [Fintype G] [Finite H] (f : G →* H) (hf : Function.Surjective f) (h : H) :
    (∑ g ∈ univ.filter (fun g : G ↦ f g = h),
      (commutatorSplitCoefficient G g - commutatorSplitCoefficient H (f g))) = 0 := by
  rw [sum_sub_distrib, sum_commutatorSplitCoefficient_fiber f hf h]
  have hLift : (∑ g ∈ univ.filter (fun g : G ↦ f g = h), commutatorSplitCoefficient H (f g)) =
      ∑ _g ∈ univ.filter (fun g : G ↦ f g = h), commutatorSplitCoefficient H h := by
    apply sum_congr rfl
    intro g hg
    rw [(mem_filter.mp hg).2]
  rw [hLift, sum_const, nsmul_eq_mul, card_surjective_fiber f hf h, sub_self]

#print axioms FieldTarget.sum_commutatorSplitCoefficient_fiber
#print axioms FieldTarget.average_commutatorSplitCoefficient_fiber
#print axioms FieldTarget.sum_commutatorSplitCoefficient_fiber_correction_eq_zero

end
end FieldTarget
