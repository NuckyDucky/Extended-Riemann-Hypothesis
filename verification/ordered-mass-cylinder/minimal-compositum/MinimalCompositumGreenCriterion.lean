import MinimalCompositumPlanimeter
import MinimalCompositumShortGaps

/-! Sufficient bounds for the restricted field's positive area using integer partitions. -/

namespace FieldTarget.MinimalCompositum

open DyadicPrimeWindow Finset Filter
open scoped Classical
open private clippedLogEndpoint from DyadicCellArea

noncomputable section

local notation "S" => relativeNonsplitPrimeCellScore CommutatorField Upper

def integerPositiveArea (p q : ℕ) : ℝ := closedPrimeArea (Real.log p) (Real.log q)

def integerNegativeArea (p q : ℕ) : ℝ :=
  positiveAreaCellSum (fun j ↦ -S j) (1/2) (Real.log p) (Real.log q)

private theorem integer_cell_area (a : ℕ → ℝ) {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q) :
    positiveAreaCellSum a (1/2) (Real.log p) (Real.log q) =
      ∑ j ∈ Ico p q, max (a j) 0 / (1/2 : ℝ) *
        (Real.exp (-(1/2 : ℝ) * Real.log j) - Real.exp (-(1/2 : ℝ) * Real.log (j + 1 : ℕ))) := by
  rw [positiveAreaCellSum, Real.exp_log (Nat.cast_pos.mpr hp),
    Real.exp_log (Nat.cast_pos.mpr (hp.trans_le hpq)), Nat.floor_natCast, Nat.ceil_natCast]
  apply sum_congr rfl
  intro j hj
  obtain ⟨hpj, hjq⟩ := mem_Ico.mp hj
  have hclip {k : ℕ} (hpk : p ≤ k) (hkq : k ≤ q) :
      clippedLogEndpoint (Real.log p) (Real.log q) k = Real.log k := by
    unfold clippedLogEndpoint
    rw [min_eq_right (Real.log_le_log (Nat.cast_pos.mpr (hp.trans_le hpk)) (Nat.cast_le.mpr hkq)),
      max_eq_right (Real.log_le_log (Nat.cast_pos.mpr hp) (Nat.cast_le.mpr hpk))]
  rw [hclip hpj hjq.le, hclip (by omega : p ≤ j + 1) (by omega : j + 1 ≤ q)]

private theorem integer_area_additive (a : ℕ → ℝ) {p q r : ℕ}
    (hp : 0 < p) (hpq : p ≤ q) (hqr : q ≤ r) :
    positiveAreaCellSum a (1/2) (Real.log p) (Real.log r) =
      positiveAreaCellSum a (1/2) (Real.log p) (Real.log q) +
        positiveAreaCellSum a (1/2) (Real.log q) (Real.log r) := by
  rw [integer_cell_area a hp (hpq.trans hqr), integer_cell_area a hp hpq,
    integer_cell_area a (hp.trans_le hpq) hqr, sum_Ico_consecutive _ hpq hqr]

/-- Both rectified areas add exactly at an integer marker. -/
theorem integer_areas_additive {p q r : ℕ} (hp : 0 < p) (hpq : p ≤ q) (hqr : q ≤ r) :
    integerPositiveArea p r = integerPositiveArea p q + integerPositiveArea q r ∧
    integerNegativeArea p r = integerNegativeArea p q + integerNegativeArea q r := by
  refine ⟨?_, integer_area_additive _ hp hpq hqr⟩
  unfold integerPositiveArea
  simp only [← positiveArea_eq_closedPrimeArea]
  exact integer_area_additive _ hp hpq hqr

private theorem integer_area_partition (a : ℕ → ℝ) (g : ℕ → ℕ) (hg : Monotone g)
    (h0 : 0 < g 0) (n : ℕ) :
    positiveAreaCellSum a (1/2) (Real.log (g 0)) (Real.log (g n)) =
      ∑ i ∈ range n, positiveAreaCellSum a (1/2) (Real.log (g i)) (Real.log (g (i + 1))) := by
  induction n with
  | zero => rw [integer_cell_area a h0 le_rfl]; simp
  | succ n ih =>
    rw [integer_area_additive a h0 (hg (Nat.zero_le n)) (hg (Nat.le_succ n)), sum_range_succ, ih]

/-- A partition of integer markers accounts for both full-window rectified areas. -/
theorem integer_areas_eq_partition_sum (g : ℕ → ℕ) (hg : Monotone g) (h0 : 0 < g 0) (n : ℕ) :
    integerPositiveArea (g 0) (g n) = ∑ i ∈ range n, integerPositiveArea (g i) (g (i + 1)) ∧
    integerNegativeArea (g 0) (g n) = ∑ i ∈ range n, integerNegativeArea (g i) (g (i + 1)) := by
  refine ⟨?_, integer_area_partition _ g hg h0 n⟩
  unfold integerPositiveArea
  simp only [← positiveArea_eq_closedPrimeArea]
  exact integer_area_partition _ g hg h0 n

def integerBlockNet (g : ℕ → ℕ) (i : ℕ) : ℝ :=
  integerPositiveArea (g i) (g (i + 1)) - integerNegativeArea (g i) (g (i + 1))

def partitionPositiveNet (g : ℕ → ℕ) (n : ℕ) : ℝ :=
  max (∑ i ∈ range n, integerBlockNet g i) 0

def partitionJoin (g : ℕ → ℕ) (n : ℕ) : ℝ := PrimeHorn.joinCost (range n) (integerBlockNet g)

private def isShortBlock (g : ℕ → ℕ) (i : ℕ) : Prop :=
  ((g (i + 1) - g i : ℕ) : ℝ) ≤ 2 * Real.sqrt (g i)

/-- Keep the actual smaller signed area on each block longer than two square roots. -/
def partitionLongInside (g : ℕ → ℕ) (n : ℕ) : ℝ :=
  ∑ i ∈ (range n).filter (fun i ↦ ¬ isShortBlock g i),
    min (integerPositiveArea (g i) (g (i + 1))) (integerNegativeArea (g i) (g (i + 1)))

/-- The short blocks cost at most the displayed logarithmic term. The other
three terms are the long-block inside cost, join cost, and positive net. -/
theorem integer_partition_positive_area_le (g : ℕ → ℕ) (hg : Monotone g)
    (hfirst : 46 ≤ g 0) (n : ℕ) :
    integerPositiveArea (g 0) (g n) ≤
      32 * Real.log (g n) * (Real.log (g n) - Real.log (g 0)) +
        partitionLongInside g n + partitionJoin g n + partitionPositiveNet g n := by
  let P (i : ℕ) := integerPositiveArea (g i) (g (i + 1))
  let N (i : ℕ) := integerNegativeArea (g i) (g (i + 1))
  let short := (range n).filter (isShortBlock g)
  have hshort := sum_min_signed_areas_short_integer_blocks g hg hfirst n short
    (filter_subset _ _) (fun i hi ↦ (mem_filter.mp hi).2)
  have hsplit := sum_filter_add_sum_filter_not (range n) (isShortBlock g) (fun i ↦ min (P i) (N i))
  change (∑ i ∈ short, min (P i) (N i)) + partitionLongInside g n = _ at hsplit
  change (∑ i ∈ short, min (P i) (N i)) ≤ _ at hshort
  have hadd := (integer_areas_eq_partition_sum g hg ((by decide : 0 < 46).trans_le hfirst) n).1
  change _ = ∑ i ∈ range n, P i at hadd
  have h := block_positive_eq_inside_join_net (range n) P N
  change (∑ i ∈ range n, P i) = (∑ i ∈ range n, min (P i) (N i)) +
    partitionJoin g n + partitionPositiveNet g n at h
  rw [hadd, h, ← hsplit]
  linarith only [hshort]

/-- Simultaneous estimates on the same arbitrarily late integer partitions suffice
for the cofinal positive area. The width is fixed before requesting a late window. -/
theorem cofinalArea_of_integer_green_budgets
    (budgets : ∀ η : ℝ, 0 < η → η < 1/2 → ∃ δ > 0, ∀ t : ℝ,
      ∃ (g : ℕ → ℕ) (n : ℕ), Monotone g ∧ 46 ≤ g 0 ∧ t ≤ Real.log (g 0) ∧
        Real.log (g n) = (1 + δ) * Real.log (g 0) ∧
        partitionLongInside g n ≤ Real.exp (η * Real.log (g 0)) ∧
        partitionJoin g n ≤ Real.exp (η * Real.log (g 0)) ∧
        partitionPositiveNet g n ≤ Real.exp (η * Real.log (g 0))) : CofinalPositiveCellArea S := by
  intro η hη hη'
  obtain ⟨δ, hδ, good⟩ := budgets (η/2) (by linarith) (by linarith)
  let C := 32 * δ * (1 + δ)
  obtain ⟨T, hT⟩ := eventually_atTop.1
    (((isLittleO_pow_exp_pos_mul_atTop 2 (show 0 < η/2 by linarith)).const_mul_left C).bound
      (by norm_num : (0 : ℝ) < 1))
  refine ⟨δ, hδ, ?_⟩
  intro t
  obtain ⟨g, n, hg, hfirst, hstart, hwidth, hlong, hjoin, hnet⟩ := good (max t (max T (6/η)))
  let U := Real.log (g 0)
  have hU : 0 ≤ U := Real.log_natCast_nonneg _
  have hT' : T ≤ U := (le_max_left T (6/η)).trans ((le_max_right t _).trans hstart)
  have hlarge : 6/η ≤ U := (le_max_right T (6/η)).trans ((le_max_right t _).trans hstart)
  have hpoly : C * U^2 ≤ Real.exp (η/2 * U) := by
    refine (le_abs_self _).trans ?_
    simpa [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using hT U hT'
  have hfour : 4 ≤ Real.exp (η/2 * U) := by
    have h := (div_le_iff₀ hη).mp hlarge
    nlinarith only [Real.add_one_le_exp (η/2 * U), h]
  refine ⟨U, (le_max_left _ _).trans hstart, hU, ?_⟩
  rw [positiveArea_eq_closedPrimeArea, ← hwidth]
  calc
    _ = integerPositiveArea (g 0) (g n) := rfl
    _ ≤ C * U^2 + partitionLongInside g n + partitionJoin g n + partitionPositiveNet g n := by
      have h := integer_partition_positive_area_le g hg hfirst n
      rw [hwidth] at h
      calc
        _ ≤ _ := h
        _ = _ := by dsimp [C, U]; ring
    _ ≤ 4 * Real.exp (η/2 * U) := by linarith only [hpoly, hlong, hjoin, hnet]
    _ ≤ Real.exp (η/2 * U) * Real.exp (η/2 * U) :=
      mul_le_mul_of_nonneg_right hfour (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end
end FieldTarget.MinimalCompositum

#print axioms FieldTarget.MinimalCompositum.integer_areas_additive
#print axioms FieldTarget.MinimalCompositum.integer_areas_eq_partition_sum
#print axioms FieldTarget.MinimalCompositum.integer_partition_positive_area_le
#print axioms FieldTarget.MinimalCompositum.cofinalArea_of_integer_green_budgets
