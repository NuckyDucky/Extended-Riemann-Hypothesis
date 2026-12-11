import SignedPrimePairPeaks

/-! The residue-one support leaves only the exact diagonal for H below 12. -/
namespace FieldTarget.PrimePairs
open Finset
open scoped Classical

theorem separated_distant (a : ℕ → ℝ) (H m : ℕ) (hh : H < 12)
    (h : ∀ p ∈ shell m, a p ≠ 0 → p % 12 = 1) :
    distant a H m = distinct a m := by
  rw [← distant_zero]
  unfold distant
  refine sum_congr rfl fun p hp => ?_
  rw [sum_filter,sum_filter]
  refine sum_congr rfl fun q hq => ?_
  by_cases hp0 : a p = 0
  · simp [hp0]
  by_cases hq0 : a q = 0
  · simp [hq0]
  have h1 := h p hp hp0
  have h2 := h q hq hq0
  have he : near H p q ↔ near 0 p q := by unfold near; omega
  by_cases e : near H p q
  · rw [ite_eq_right (not_not.mpr e), ite_eq_right (not_not.mpr (he.mp e))]
  · rw [ite_eq_left e,ite_eq_left (mt he.mpr e)]

theorem peak_requires_seven (a : ℕ → ℝ) (H m : ℕ) (hH : 1 ≤ H)
    (h : ∀ p ∈ shell m, a p ≠ 0 → p % 12 = 1)
    (hp : 0 < peak a H m) : 7*diagonal a m < (max (score a m) 0)^2 := by
  obtain ⟨hs,hf,hb⟩ := peak_witness a H m hp
  rw [max_eq_left hs.le]
  have hd : 0 ≤ diagonal a m := sum_nonneg fun _ _ => sq_nonneg _
  by_cases h3 : H < 3
  · rw [separated_distant a H m (by omega) h] at hf
    have h1 : (1:ℝ) ≤ H := by exact_mod_cast hH
    have hc : 3*diagonal a m ≤ bandCost a H m :=
      mul_le_mul_of_nonneg_right (by linarith : (3:ℝ) ≤ 2*(H:ℝ)+1) hd
    rw [split_square]
    linarith only [hc,hf]
  · have h3' : (3:ℝ) ≤ H := by exact_mod_cast (le_of_not_gt h3)
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (by linarith : (7:ℝ) ≤ 2*(H:ℝ)+1) hd) hb

theorem no_peak_of_seven (a : ℕ → ℝ) (H m : ℕ) (hH : 1 ≤ H)
    (h : ∀ p ∈ shell m, a p ≠ 0 → p % 12 = 1)
    (hseven : (max (score a m) 0)^2 ≤ 7*diagonal a m) :
    peak a H m = 0 := by
  apply le_antisymm _ (peak_bounds a H m).1
  exact le_of_not_gt fun hp => hseven.not_gt (peak_requires_seven a H m hH h hp)

end FieldTarget.PrimePairs

#print axioms FieldTarget.PrimePairs.separated_distant
#print axioms FieldTarget.PrimePairs.peak_requires_seven
#print axioms FieldTarget.PrimePairs.no_peak_of_seven
