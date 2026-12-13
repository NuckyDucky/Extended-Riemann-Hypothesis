import MinimalCompositumGreenCriterion

/-! A second moment of the raw integer gaps controls the cancellation inside long blocks. -/

namespace FieldTarget.MinimalCompositum

open Finset
open scoped Classical
open private isShortBlock from MinimalCompositumGreenCriterion

noncomputable section

/-- The squared raw gap controls the smaller of the two actual block areas. -/
theorem min_integer_areas_le_gap_sq {p q : ℕ} (hp : 46 ≤ p) (hpq : p ≤ q) :
    min (integerPositiveArea p q) (integerNegativeArea p q) ≤
      (16 * Real.log q / ((p : ℝ) * Real.sqrt p)) * ((q - p : ℕ) : ℝ)^2 := by
  have hp' : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hq' : (0 : ℝ) < q := hp'.trans_le (Nat.cast_le.mpr hpq)
  have hlog : Real.log q - Real.log p ≤ ((q - p : ℕ) : ℝ) / p := by
    rw [← Real.log_div hq'.ne' hp'.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hq' hp')).trans_eq ?_
    rw [Nat.cast_sub hpq, sub_div, div_self hp'.ne']
  refine (min_signed_areas_integer_bound hp hpq).trans ?_
  calc
    _ ≤ (16 * ((q - p : ℕ) : ℝ) * Real.log q) *
        ((((q - p : ℕ) : ℝ) / p) / Real.sqrt p) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlog (Real.sqrt_nonneg _))
        (mul_nonneg (by positivity) (Real.log_natCast_nonneg _))
    _ = _ := by rw [div_div]; ring

/-- The moment uses exactly the long blocks in the Green partition budget. -/
def longGapSquareSum (g : ℕ → ℕ) (n : ℕ) : ℝ :=
  ∑ i ∈ (range n).filter (fun i ↦ ¬ isShortBlock g i),
    ((g (i + 1) - g i : ℕ) : ℝ)^2

/-- Keep the exact position-dependent weights for sums that span several scales. -/
theorem partitionLongInside_le_weighted_gap_sq (g : ℕ → ℕ) (hg : Monotone g)
    (hfirst : 46 ≤ g 0) (n : ℕ) :
    partitionLongInside g n ≤
      ∑ i ∈ (range n).filter (fun i ↦ ¬ isShortBlock g i),
        (16 * Real.log (g (i + 1)) / ((g i : ℝ) * Real.sqrt (g i))) *
          ((g (i + 1) - g i : ℕ) : ℝ)^2 := by
  unfold partitionLongInside
  exact sum_le_sum fun i _ ↦
    min_integer_areas_le_gap_sq (hfirst.trans (hg (Nat.zero_le i))) (hg (Nat.le_succ i))

/-- Pull out one weight over a finite marker range, using only its initial and final markers. -/
theorem partitionLongInside_le_gap_square_sum (g : ℕ → ℕ) (hg : Monotone g)
    (hfirst : 46 ≤ g 0) (n : ℕ) :
    partitionLongInside g n ≤
      (16 * Real.log (g n) / ((g 0 : ℝ) * Real.sqrt (g 0))) * longGapSquareSum g n := by
  refine (partitionLongInside_le_weighted_gap_sq g hg hfirst n).trans ?_
  unfold longGapSquareSum
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro i hi
  have h0 : (0 : ℝ) < g 0 := Nat.cast_pos.mpr (by omega)
  have hiN : i + 1 ≤ n := Nat.succ_le_of_lt (mem_range.mp (mem_filter.mp hi).1)
  have hi₀ : (g 0 : ℝ) ≤ g i := Nat.cast_le.mpr (hg (Nat.zero_le i))
  have hcast : (g (i + 1) : ℝ) ≤ g n := Nat.cast_le.mpr (hg hiN)
  have hipos : (0 : ℝ) < g (i + 1) := h0.trans_le
    (Nat.cast_le.mpr (hg (Nat.zero_le (i + 1))))
  have hnum := mul_le_mul_of_nonneg_left (Real.log_le_log hipos hcast) (by norm_num : (0 : ℝ) ≤ 16)
  have hdenom := mul_le_mul hi₀ (Real.sqrt_le_sqrt hi₀) (Real.sqrt_nonneg _) (h0.le.trans hi₀)
  exact mul_le_mul_of_nonneg_right
    (div_le_div₀ (mul_nonneg (by norm_num) (Real.log_natCast_nonneg _)) hnum
      (mul_pos h0 (Real.sqrt_pos.mpr h0)) hdenom) (sq_nonneg _)

/-- The full positive area with the long-block inside cost replaced by the gap moment. -/
theorem integer_partition_positive_area_le_gap_moment (g : ℕ → ℕ) (hg : Monotone g)
    (hfirst : 46 ≤ g 0) (n : ℕ) :
    integerPositiveArea (g 0) (g n) ≤
      32 * Real.log (g n) * (Real.log (g n) - Real.log (g 0)) +
        (16 * Real.log (g n) / ((g 0 : ℝ) * Real.sqrt (g 0))) * longGapSquareSum g n +
        partitionJoin g n + partitionPositiveNet g n := by
  have h := integer_partition_positive_area_le g hg hfirst n
  have hm := partitionLongInside_le_gap_square_sum g hg hfirst n
  linarith only [h, hm]

end
end FieldTarget.MinimalCompositum

#print axioms FieldTarget.MinimalCompositum.min_integer_areas_le_gap_sq
#print axioms FieldTarget.MinimalCompositum.partitionLongInside_le_weighted_gap_sq
#print axioms FieldTarget.MinimalCompositum.partitionLongInside_le_gap_square_sum
#print axioms FieldTarget.MinimalCompositum.integer_partition_positive_area_le_gap_moment
