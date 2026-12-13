import PacketBridge

namespace CylinderBand
open Finset Real PrimeHorn Twelve
open scoped Classical
noncomputable section

/-- Chronological order. Every distant pair has exactly one earlier index. -/
theorem twice_forward (S : Finset ℕ) (H : ℕ) (f : ℕ → ℕ → ℝ)
    (hs : ∀ p q, f p q = f q p) :
    (∑ p ∈ S, ∑ q ∈ S.filter (fun q => ¬ closePair H p q), f p q) =
    2 * ∑ q ∈ S, ∑ p ∈ S.filter (fun p => p+H < q), f p q := by
  let u (p q : ℕ) := if p+H < q then f p q else 0
  have h (p q : ℕ) : (if ¬ closePair H p q then f p q else 0) = u p q + u q p := by
    unfold u closePair
    split_ifs <;> first | omega | simp [hs p q]
  simp only [sum_filter,h,sum_add_distrib]
  rw [sum_comm (f := u),two_mul]

def pairRead (P : PlaceChoices) (a b l : ℝ) (p q : ℕ) :=
  term primeFactor a b l p q * dot (paintAt P p) (paintAt P q)

theorem pair_symm (P : PlaceChoices) (a b l : ℝ) (p q : ℕ) :
    pairRead P a b l p q = pairRead P a b l q p := by
  have hd (i j : Label) : dot i j = dot j i := by
    unfold dot
    congr 1
    exact sum_congr rfl fun _ _ => mul_comm _ _
  unfold pairRead term kernel
  rw [hd,mul_comm (primeFactor p) (primeFactor q),min_comm (log p) (log q),
    max_comm (log p-l) (log q-l)]

def forward (P : PlaceChoices) (N H : ℕ) (a b l : ℝ) :=
  ∑ q ∈ sample N, ∑ p ∈ (sample N).filter (fun p => p+H < q), pairRead P a b l p q

theorem chronological (P : PlaceChoices) (N H : ℕ) (T R l : ℝ) :
    test P N H T R l =
    2 * forward P N H (T-2*R) (T+2*R) l +
      center (sample N) primeFactor (T-2*R) (T+2*R) l 1 / 24 := by
  rw [← gramTest_eq]
  unfold gramTest forward
  rw [← twice_forward _ _ _ (pair_symm P _ _ _)]
  unfold pairRead center
  ring

theorem weight_pos (P : PlaceChoices) (i : Label) (p : ℕ) :
    0 ≤ classWeight P i.1 i.2 p := by
  unfold classWeight
  split
  · have hs := size_min i
    change 1 ≤ i.2.size at hs
    have hp : 0 ≤ primeFactor p := by
      by_cases h : p = 0
      · simp [h,primeFactor]
      have h1 : (1:ℝ) ≤ p := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr h)
      exact mul_nonneg (div_nonneg (sub_nonneg.mpr h1) (sq_nonneg _)) (log_natCast_nonneg p)
    exact div_nonneg hp (zero_le_one.trans hs)
  · exact le_rfl

theorem test_le_joint (P : PlaceChoices) (N H : ℕ) (T R l : ℝ) :
    test P N H T R l ≤ jointEnergy P N (T-2*R) (T+2*R) l := by
  unfold test jointEnergy
  rw [← combine _ _ _ _ _ _ _ _ _ _ (fun p hp => paint_mem P (sample_unit N p hp))
    (fun i _ => lt_of_lt_of_le zero_lt_one (size_min i))]
  refine sum_le_sum fun i hi => ?_
  rw [weight_match P hi,energy_eq,far]
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans (size_min i))
  refine add_le_add ?_ le_rfl
  refine sum_le_sum fun p _ => ?_
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun q _ _ =>
    mul_nonneg (mul_nonneg (weight_pos P i p) (weight_pos P i q)) (le_max_right _ _)

end
end CylinderBand
#print axioms CylinderBand.twice_forward
#print axioms CylinderBand.pair_symm
#print axioms CylinderBand.chronological
#print axioms CylinderBand.weight_pos
#print axioms CylinderBand.test_le_joint
