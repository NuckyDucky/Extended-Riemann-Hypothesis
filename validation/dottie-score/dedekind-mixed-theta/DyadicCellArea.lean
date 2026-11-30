import DyadicWindowArea

/-! Exact finite integration of a signed dyadic window. The cutoff cell is
`m < x ≤ m + 1`, with the lower endpoint open. -/

namespace DyadicPrimeWindow

open Finset MeasureTheory Set

noncomputable section

/-- The integer indices in the dyadic shell throughout a cutoff cell. -/
def cellIndices (m : ℕ) : Finset ℕ :=
  (range (m + 1)).filter (fun n ↦ m < 2 * n)

theorem window_eq_cellSum (b : ℕ → ℝ) {m : ℕ} {x : ℝ}
    (hLo : (m : ℝ) < x) (hHi : x ≤ ((m + 1 : ℕ) : ℝ)) :
    window b x = ∑ n ∈ cellIndices m, b n := by
  have hx : 0 ≤ x := (Nat.cast_nonneg m).trans hLo.le
  rw [window_eq_sum b hx]
  congr 1
  ext n
  simp only [cellIndices, mem_filter, Finset.mem_range]
  have hUpper : (n : ℝ) < x ↔ n < m + 1 := by
    constructor
    · intro h
      exact_mod_cast h.trans_le hHi
    · intro h
      have hn : (n : ℝ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.mp h
      exact hn.trans_lt hLo
  have hLower : x / 2 ≤ (n : ℝ) ↔ m < 2 * n := by
    constructor
    · intro h
      have hCast : (m : ℝ) < ((2 * n : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast hCast
    · intro h
      have hCast : ((m + 1 : ℕ) : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_iff.mpr h
      have hHi' : x ≤ (m : ℝ) + 1 := by simpa only [Nat.cast_add, Nat.cast_one] using hHi
      push_cast at hCast
      linarith only [hHi', hCast]
  have hFloor : (n : ℝ) < x → n < ⌊x⌋₊ + 1 :=
    fun h ↦ Nat.lt_succ_of_le (Nat.le_floor h.le)
  exact ⟨fun h ↦ ⟨hUpper.mp h.2.2, hLower.mp h.2.1⟩,
    fun h ↦ ⟨hFloor (hUpper.mpr h.1), hLower.mpr h.2, hUpper.mpr h.1⟩⟩

private def clippedLogEndpoint (U V : ℝ) (m : ℕ) : ℝ :=
  max U (min V (Real.log (m : ℝ)))

/-- Integrate the positive part of each cell score against the exponential
weight, clipping both ends to the requested log interval. -/
def positiveAreaCellSum (score : ℕ → ℝ) (a U V : ℝ) : ℝ :=
  ∑ m ∈ Finset.Ico ⌊Real.exp U⌋₊ ⌈Real.exp V⌉₊,
    max (score m) 0 / a *
      (Real.exp (-a * clippedLogEndpoint U V m) -
        Real.exp (-a * clippedLogEndpoint U V (m + 1)))

private theorem cell_posPart_eqOn (b : ℕ → ℝ) (a : ℝ) {m : ℕ} {l r : ℝ}
    (hLo : (m : ℝ) ≤ Real.exp l) (hHi : Real.exp r ≤ ((m + 1 : ℕ) : ℝ)) :
    EqOn (fun u ↦ max (logWindow b a u) 0)
      (fun u ↦ max (∑ n ∈ cellIndices m, b n) 0 * Real.exp (-a * u)) (Set.Ioc l r) := by
  intro u hu
  have h₁ := hLo.trans_lt (Real.exp_lt_exp.mpr hu.1)
  have h₂ := (Real.exp_le_exp.mpr hu.2).trans hHi
  simp only [logWindow, window_eq_cellSum b h₁ h₂]
  simpa only [zero_mul] using
    (max_mul_of_nonneg (∑ n ∈ cellIndices m, b n) 0 (Real.exp_nonneg (-a * u))).symm

private theorem cell_integral (b : ℕ → ℝ) {a : ℝ} (ha : 0 < a) {m : ℕ} {l r : ℝ}
    (hlr : l ≤ r) (hLo : (m : ℝ) ≤ Real.exp l) (hHi : Real.exp r ≤ ((m + 1 : ℕ) : ℝ)) :
    IntervalIntegrable (fun u ↦ max (logWindow b a u) 0) volume l r ∧
      (∫ u in l..r, max (logWindow b a u) 0) =
        max (∑ n ∈ cellIndices m, b n) 0 / a * (Real.exp (-a * l) - Real.exp (-a * r)) := by
  have hEq := cell_posPart_eqOn b a hLo hHi
  constructor
  · apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hlr).mpr
    rw [integrableOn_congr_fun hEq measurableSet_Ioc]
    exact (show Continuous (fun u : ℝ ↦
      max (∑ n ∈ cellIndices m, b n) 0 * Real.exp (-a * u)) by fun_prop).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
  · rw [intervalIntegral.integral_of_le hlr, setIntegral_congr_fun measurableSet_Ioc hEq,
      integral_const_mul, ← intervalIntegral.integral_of_le hlr,
      intervalIntegral.integral_comp_mul_left Real.exp (neg_ne_zero.mpr ha.ne'),
      integral_exp, smul_eq_mul, inv_neg]
    ring

/-- The continuous log-window area is exactly the finite sum for any signed
sequence. Both endpoints of the log interval retain their original values. -/
theorem positiveAreaCellSum_eq_integral (b : ℕ → ℝ) {a U V : ℝ}
    (ha : 0 < a) (hU : 0 ≤ U) (hUV : U ≤ V) :
    positiveAreaCellSum (fun m ↦ ∑ n ∈ cellIndices m, b n) a U V =
      ∫ u in Set.Icc U V, max (logWindow b a u) 0 := by
  let M := ⌊Real.exp U⌋₊
  let N := ⌈Real.exp V⌉₊
  let clip := clippedLogEndpoint U V
  let g := fun u ↦ max (logWindow b a u) 0
  have hM : 1 ≤ M := Nat.le_floor (by simpa only [Nat.cast_one] using Real.one_le_exp hU)
  have hN : 1 ≤ N := Nat.ceil_pos.mpr (Real.exp_pos V)
  have hFloor : (M : ℝ) ≤ Real.exp U := Nat.floor_le (Real.exp_nonneg _)
  have hMN : M ≤ N := by
    exact_mod_cast hFloor.trans ((Real.exp_le_exp.mpr hUV).trans (Nat.le_ceil (Real.exp V)))
  have hStart : clip M = U := by
    have hM' : 0 < (M : ℝ) := by exact_mod_cast hM
    have hLog := (Real.log_le_iff_le_exp hM').mpr hFloor
    exact max_eq_left ((min_le_right V _).trans hLog)
  have hEnd : clip N = V := by
    have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
    have hLog := (Real.le_log_iff_exp_le hN').mpr (Nat.le_ceil (Real.exp V))
    change max U (min V (Real.log (N : ℝ))) = V
    rw [min_eq_left hLog, max_eq_right hUV]
  have hLim (m : ℕ) : U ≤ clip m ∧ clip m ≤ V :=
    ⟨le_max_left _ _, max_le hUV (min_le_left _ _)⟩
  have hCell (m : ℕ) (hm : m ∈ Set.Ico M N) :
      IntervalIntegrable g volume (clip m) (clip (m + 1)) ∧
      (∫ u in clip m..clip (m + 1), g u) =
        max (∑ n ∈ cellIndices m, b n) 0 / a *
          (Real.exp (-a * clip m) - Real.exp (-a * clip (m + 1))) := by
    have hmNat : 0 < m := hM.trans hm.1
    have hmPos : 0 < (m : ℝ) := by exact_mod_cast hmNat
    have hmNext : 0 < ((m + 1 : ℕ) : ℝ) := by positivity
    have hLog := Real.log_le_log hmPos (show (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) by
      exact_mod_cast Nat.le_succ m)
    have hMono : clip m ≤ clip (m + 1) := max_le_max_left U (min_le_min_left V hLog)
    by_cases hFlat : clip m = clip (m + 1)
    · simp [hFlat]
    have hStrict := lt_of_le_of_ne hMono hFlat
    have hLo : Real.log (m : ℝ) ≤ clip m := by
      by_contra! h
      have hV : V < Real.log (m : ℝ) := by
        by_contra! hV
        exact not_le_of_gt h (by
          change Real.log (m : ℝ) ≤ max U (min V (Real.log (m : ℝ)))
          rw [min_eq_right hV]
          exact le_max_right _ _)
      have he : clip m = V := by simp [clip, clippedLogEndpoint, min_eq_left hV.le, max_eq_right hUV]
      exact hStrict.not_ge (by rw [he]; exact (hLim (m + 1)).2)
    have hHi : clip (m + 1) ≤ Real.log ((m + 1 : ℕ) : ℝ) := by
      have hU' : U ≤ Real.log ((m + 1 : ℕ) : ℝ) := by
        by_contra! h
        have he : clip (m + 1) = U := max_eq_left ((min_le_right V _).trans h.le)
        exact hStrict.not_ge (by rw [he]; exact (hLim m).1)
      exact max_le hU' (min_le_right _ _)
    exact cell_integral b ha hMono ((Real.log_le_iff_le_exp hmPos).mp hLo)
      ((Real.le_log_iff_exp_le hmNext).mp hHi)
  change (∑ m ∈ Finset.Ico M N, _) = ∫ u in Set.Icc U V, g u
  calc
    _ = ∑ m ∈ Finset.Ico M N, ∫ u in clip m..clip (m + 1), g u :=
      Finset.sum_congr rfl fun m hm ↦ (hCell m (Finset.mem_Ico.mp hm)).2.symm
    _ = ∫ u in clip M..clip N, g u :=
      intervalIntegral.sum_integral_adjacent_intervals_Ico hMN (fun m hm ↦ (hCell m hm).1)
    _ = ∫ u in Set.Icc U V, g u := by
      rw [hStart, hEnd, intervalIntegral.integral_of_le hUV, integral_Icc_eq_integral_Ioc]

theorem positiveAreaCellSum_eq_windowPositiveArea (b : ℕ → ℝ) {a U δ : ℝ}
    (ha : 0 < a) (hU : 0 ≤ U) (hδ : 0 ≤ δ) :
    positiveAreaCellSum (fun m ↦ ∑ n ∈ cellIndices m, b n) a U ((1 + δ) * U) =
      windowPositiveArea (logWindow b a) 0 δ U := by
  have hUV : U ≤ (1 + δ) * U := by nlinarith only [mul_nonneg hδ hU]
  rw [positiveAreaCellSum_eq_integral b ha hU hUV]
  simp only [windowPositiveArea, zero_mul, neg_zero, Real.exp_zero, mul_one]

#print axioms window_eq_cellSum
#print axioms positiveAreaCellSum_eq_integral
#print axioms positiveAreaCellSum_eq_windowPositiveArea

end
end DyadicPrimeWindow
