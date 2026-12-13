import MinimalCompositumClosedWindows

namespace FieldTarget.MinimalCompositum

open ArtinPrimitiveRootsConjecture DyadicPrimeWindow Finset
open private clippedLogEndpoint from DyadicCellArea

noncomputable section

private abbrev score := relativeNonsplitPrimeCellScore CommutatorField Upper

private abbrev windowCells (U V : ℝ) := Ico ⌊Real.exp U⌋₊ ⌈Real.exp V⌉₊

private def logCellWidth (U V : ℝ) (m : ℕ) : ℝ :=
  clippedLogEndpoint U V (m + 1) - clippedLogEndpoint U V m

/-- Highest positive normalized height of the exponential continuation of this cell.
The cell's height is multiplied by the original critical factor `exp (-u / 2)`. -/
def positiveCellHeight (U V : ℝ) (m : ℕ) : ℝ :=
  max (score m) 0 * Real.exp (-clippedLogEndpoint U V m / 2)

/-- Logarithmic occupation of cells whose upper normalized height exceeds the threshold.
At zero, a cell contributes precisely when its signed height is positive. -/
def positiveCellOccupation (U V threshold : ℝ) : ℝ :=
  open Classical in
  ∑ m ∈ (windowCells U V).filter (fun m ↦ threshold < positiveCellHeight U V m), logCellWidth U V m

private theorem logCellWidth_nonneg {U V : ℝ} (hU : 0 ≤ U) {m : ℕ}
    (hm : m ∈ windowCells U V) : 0 ≤ logCellWidth U V m := by
  have hfirst : 1 ≤ ⌊Real.exp U⌋₊ := Nat.le_floor (by simpa using Real.one_le_exp hU)
  have hmPos : (0 : ℝ) < m := Nat.cast_pos.mpr (hfirst.trans (mem_Ico.mp hm).1)
  have hmNext : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
  exact sub_nonneg.mpr (max_le_max_left U (min_le_min_left V (Real.log_le_log hmPos hmNext)))

private theorem sum_logCellWidth {U V : ℝ} (hU : 0 ≤ U) (hUV : U ≤ V) :
    (∑ m ∈ windowCells U V, logCellWidth U V m) = V - U := by
  let M := ⌊Real.exp U⌋₊
  let N := ⌈Real.exp V⌉₊
  let clip := clippedLogEndpoint U V
  have hM : 1 ≤ M := Nat.le_floor (by simpa using Real.one_le_exp hU)
  have hN : 1 ≤ N := Nat.ceil_pos.mpr (Real.exp_pos V)
  have hFloor : (M : ℝ) ≤ Real.exp U := Nat.floor_le (Real.exp_nonneg _)
  have hMN : M ≤ N := by
    exact_mod_cast hFloor.trans ((Real.exp_le_exp.mpr hUV).trans (Nat.le_ceil (Real.exp V)))
  have hStart : clip M = U := by
    have hLog := (Real.log_le_iff_le_exp (Nat.cast_pos.mpr hM)).mpr hFloor
    exact max_eq_left ((min_le_right V _).trans hLog)
  have hEnd : clip N = V := by
    have hLog := (Real.le_log_iff_exp_le (Nat.cast_pos.mpr hN)).mpr (Nat.le_ceil (Real.exp V))
    change max U (min V (Real.log (N : ℝ))) = V
    rw [min_eq_left hLog, max_eq_right hUV]
  have telescope (r : ℕ) (hr : M ≤ r) :
      (∑ m ∈ Ico M r, (clip (m + 1) - clip m)) = clip r - clip M := by
    induction r, hr using Nat.le_induction with
    | base => simp
    | succ r hr ih => rw [sum_Ico_succ_top hr, ih]; ring
  change (∑ m ∈ Ico M N, (clip (m + 1) - clip m)) = V - U
  rw [telescope N hMN, hStart, hEnd]

private theorem exp_cell_width_le (l r : ℝ) :
    2 * (Real.exp (-l / 2) - Real.exp (-r / 2)) ≤ Real.exp (-l / 2) * (r - l) := by
  have h := Real.add_one_le_exp (-r / 2 - (-l / 2))
  rw [Real.exp_sub] at h
  have h' := (le_div_iff₀ (Real.exp_pos (-l / 2))).mp h
  nlinarith only [h']

/-- A height cap at each clipped cell, with a separate occupation bound for cells above a
threshold. Cells at or below the threshold contribute at most that threshold times their length. -/
theorem closedPrimeArea_le_threshold_add_occupation {U V threshold H : ℝ}
    (hU : 0 ≤ U) (hUV : U ≤ V)
    (hH : ∀ m ∈ windowCells U V, positiveCellHeight U V m ≤ H) :
    closedPrimeArea U V ≤ threshold * (V - U) +
      (H - threshold) * positiveCellOccupation U V threshold := by
  classical
  rw [← positiveArea_eq_closedPrimeArea]
  unfold positiveAreaCellSum
  calc
    _ ≤ ∑ m ∈ windowCells U V,
          (threshold * logCellWidth U V m +
            if threshold < positiveCellHeight U V m then (H - threshold) * logCellWidth U V m else 0) := by
      apply sum_le_sum
      intro m hm
      have hwidth := logCellWidth_nonneg hU hm
      have hcell : max (score m) 0 / (1 / 2) *
          (Real.exp (-(1 / 2) * clippedLogEndpoint U V m) -
            Real.exp (-(1 / 2) * clippedLogEndpoint U V (m + 1))) ≤
          positiveCellHeight U V m * logCellWidth U V m := by
        unfold positiveCellHeight logCellWidth
        simp only [show ∀ x : ℝ, -(1 / 2) * x = -x / 2 by intro x; ring]
        convert mul_le_mul_of_nonneg_left
          (exp_cell_width_le (clippedLogEndpoint U V m) (clippedLogEndpoint U V (m + 1)))
          (le_max_right (score m) 0) using 1 <;> ring
      refine hcell.trans ?_
      by_cases h : threshold < positiveCellHeight U V m
      · rw [ite_eq_left h, show threshold * logCellWidth U V m +
            (H - threshold) * logCellWidth U V m = H * logCellWidth U V m by ring]
        exact mul_le_mul_of_nonneg_right (hH m hm) hwidth
      · rw [ite_eq_right h, add_zero]
        exact mul_le_mul_of_nonneg_right (le_of_not_gt h) hwidth
    _ = _ := by
      rw [sum_add_distrib, ← mul_sum, sum_logCellWidth hU hUV, positiveCellOccupation,
        mul_sum, sum_filter]

/-- The actual critical positive area is bounded by a cap on normalized positive height
times the logarithmic length of its positive cells. -/
theorem closedPrimeArea_le_height_mul_occupation {U V H : ℝ}
    (hU : 0 ≤ U) (hUV : U ≤ V)
    (hH : ∀ m ∈ windowCells U V, positiveCellHeight U V m ≤ H) :
    closedPrimeArea U V ≤ H * positiveCellOccupation U V 0 := by
  simpa only [zero_mul, zero_add, sub_zero] using
    (closedPrimeArea_le_threshold_add_occupation (threshold := 0) hU hUV hH)

/-- One simultaneous height-and-occupation bound per cofinal window suffices for the
original Step 5 positive-area condition, with its fixed relative log width. -/
theorem cofinalArea_of_height_occupation
    (bound : ∀ κ : ℝ, 0 < κ → κ < 1 / 2 → ∃ δ > 0, ∀ t : ℝ, ∃ U ≥ t, 0 ≤ U ∧
      ∃ H : ℝ, (∀ m ∈ windowCells U ((1 + δ) * U), positiveCellHeight U ((1 + δ) * U) m ≤ H) ∧
        H * positiveCellOccupation U ((1 + δ) * U) 0 ≤ Real.exp (κ * U)) :
    CofinalPositiveCellArea score := by
  intro κ hκ hκ'
  obtain ⟨δ, hδ, late⟩ := bound κ hκ hκ'
  refine ⟨δ, hδ, fun t ↦ ?_⟩
  obtain ⟨U, ht, hU, H, hH, hProduct⟩ := late t
  refine ⟨U, ht, hU, ?_⟩
  rw [positiveArea_eq_closedPrimeArea]
  have hUV : U ≤ (1 + δ) * U := by nlinarith only [mul_nonneg hδ.le hU]
  exact (closedPrimeArea_le_height_mul_occupation hU hUV hH).trans hProduct

private def positiveCellArea (U V : ℝ) (m : ℕ) : ℝ :=
  max (score m) 0 / (1 / 2) *
    (Real.exp (-(1 / 2) * clippedLogEndpoint U V m) -
      Real.exp (-(1 / 2) * clippedLogEndpoint U V (m + 1)))

/-- Sum of the squared normalized cell averages, each times its exact log duration.
A cell of zero duration contributes zero. Each numerator uses the exact exponential integral. -/
def positiveCellMeanSquare (U V : ℝ) : ℝ :=
  ∑ m ∈ windowCells U V, positiveCellArea U V m ^ 2 / logCellWidth U V m

/-- Weighted Cauchy–Schwarz on the positive cells, using their exact normalized average
heights. Negative cells have zero mass and consume none of the occupation on the right. -/
theorem closedPrimeArea_sq_le_occupation_mul_meanSquare {U V : ℝ} (hU : 0 ≤ U) :
    closedPrimeArea U V ^ 2 ≤ positiveCellOccupation U V 0 * positiveCellMeanSquare U V := by
  classical
  rw [← positiveArea_eq_closedPrimeArea, positiveCellOccupation, sum_filter, positiveCellMeanSquare]
  change (∑ m ∈ windowCells U V, positiveCellArea U V m) ^ 2 ≤ _
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul
  · intro m hm
    split
    · exact logCellWidth_nonneg hU hm
    · exact le_rfl
  · exact fun m hm ↦ div_nonneg (sq_nonneg _) (logCellWidth_nonneg hU hm)
  · intro m hm
    by_cases h : 0 < positiveCellHeight U V m
    · rw [ite_eq_left h]
      obtain hw | hw := (logCellWidth_nonneg hU hm).eq_or_lt'
      · have hend : clippedLogEndpoint U V (m + 1) = clippedLogEndpoint U V m :=
          sub_eq_zero.mp hw
        simp only [positiveCellArea, hend, sub_self, mul_zero, zero_pow (by decide : 2 ≠ 0),
          zero_div, mul_zero, le_refl]
      · rw [mul_div_cancel₀ _ hw.ne']
    · rw [ite_eq_right h, zero_mul]
      have hscore : max (score m) 0 = 0 := by
        apply le_antisymm _ (le_max_right _ _)
        exact le_of_not_gt fun hpos ↦
          h (mul_pos hpos (Real.exp_pos _))
      simp [positiveCellArea, hscore]

/-- The squared Cauchy–Schwarz budget on cofinal windows implies the Step 5 area allowance. -/
theorem cofinalArea_of_occupation_meanSquare
    (bound : ∀ κ : ℝ, 0 < κ → κ < 1 / 2 → ∃ δ > 0, ∀ t : ℝ, ∃ U ≥ t, 0 ≤ U ∧
      positiveCellOccupation U ((1 + δ) * U) 0 * positiveCellMeanSquare U ((1 + δ) * U) ≤
        Real.exp (2 * κ * U)) : CofinalPositiveCellArea score := by
  intro κ hκ hκ'
  obtain ⟨δ, hδ, late⟩ := bound κ hκ hκ'
  refine ⟨δ, hδ, fun t ↦ ?_⟩
  obtain ⟨U, ht, hU, hProduct⟩ := late t
  refine ⟨U, ht, hU, ?_⟩
  rw [positiveArea_eq_closedPrimeArea]
  apply le_of_sq_le_sq _ (Real.exp_nonneg _)
  calc
    _ ≤ positiveCellOccupation U ((1 + δ) * U) 0 * positiveCellMeanSquare U ((1 + δ) * U) :=
      closedPrimeArea_sq_le_occupation_mul_meanSquare hU
    _ ≤ Real.exp (2 * κ * U) := hProduct
    _ = _ := by rw [pow_two, ← Real.exp_add]; congr 1; ring

end
end FieldTarget.MinimalCompositum

#print axioms FieldTarget.MinimalCompositum.closedPrimeArea_le_threshold_add_occupation
#print axioms FieldTarget.MinimalCompositum.closedPrimeArea_le_height_mul_occupation
#print axioms FieldTarget.MinimalCompositum.cofinalArea_of_height_occupation
#print axioms FieldTarget.MinimalCompositum.closedPrimeArea_sq_le_occupation_mul_meanSquare
#print axioms FieldTarget.MinimalCompositum.cofinalArea_of_occupation_meanSquare
