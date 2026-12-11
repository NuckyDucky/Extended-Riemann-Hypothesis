import SignedPrimePairPeaks

/-! The residue-one support leaves only the exact diagonal for H below 12. -/
namespace FieldTarget.PrimePairs
open Finset
open scoped Classical

/-- Distance zero deletes exactly the diagonal. -/
theorem distant_zero (a : ℕ → ℝ) (m : ℕ) :
    distant a 0 m = distinct a m := by
  unfold distant distinct
  refine sum_congr rfl fun p _ => ?_
  have hs : (shell m).filter (fun q => ¬ near 0 p q) = (shell m).erase p := by
    apply Finset.ext
    intro q
    constructor
    · intro hq
      obtain ⟨hmq,hn⟩ := Finset.mem_filter.mp hq
      refine Finset.mem_erase.mpr ⟨?_,hmq⟩
      intro heq
      subst q
      exact hn ⟨le_rfl,le_rfl⟩
    · intro hq
      obtain ⟨hne,hmq⟩ := Finset.mem_erase.mp hq
      have hn : ¬ near 0 p q := by
        intro ht
        exact hne (Nat.le_antisymm ht.2 ht.1)
      exact (Finset.mem_filter (p := fun r : ℕ => ¬ near 0 p r) (s := shell m)
        (a := q)).mpr ⟨hmq,hn⟩
  rw [hs]

/-- A positive excess at any distance requires a strict three-diagonal
crossing. At zero distance use the exact identity rather than the band bound. -/
theorem peak_requires_three (a : ℕ → ℝ) (H m : ℕ) (h : 0 < peak a H m) :
    3*diagonal a m < (max (score a m) 0)^2 := by
  obtain ⟨hs,hf,hb⟩ := peak_witness a H m h
  rw [max_eq_left hs.le]
  cases H with
  | zero =>
    rw [distant_zero] at hf
    rw [split_square]
    simp only [bandCost, Nat.cast_zero, mul_zero, zero_add, one_mul] at hf
    linarith only [hf]
  | succ H =>
    have hd : 0 ≤ diagonal a m := sum_nonneg fun _ _ => sq_nonneg _
    refine lt_of_le_of_lt ?_ hb
    unfold bandCost
    exact mul_le_mul_of_nonneg_right (by push_cast; linarith [(Nat.cast_nonneg (α := ℝ) H)]) hd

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

#print axioms FieldTarget.PrimePairs.distant_zero
#print axioms FieldTarget.PrimePairs.peak_requires_three
#print axioms FieldTarget.PrimePairs.separated_distant
#print axioms FieldTarget.PrimePairs.peak_requires_seven
#print axioms FieldTarget.PrimePairs.no_peak_of_seven
