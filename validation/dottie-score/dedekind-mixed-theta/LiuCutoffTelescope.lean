import TwoCutoffRamp
import Mathlib.Algebra.Field.GeomSum

/-! Weighted telescoping for a sequence of remainders, applied to successive
two-cutoff readings of the same centered prime-power sum. -/

namespace RampPrimeWindow

open Finset
open scoped ArithmeticFunction.vonMangoldt

noncomputable section

/-- Each step compares a reading with a rescaled successor. The product of
the preceding scales puts the local differences in the same units. -/
theorem weightedRemainder_sum (scale reading : ℕ → ℝ) (N : ℕ) :
    (∑ j ∈ range N, (∏ i ∈ range j, scale i) *
      (reading j - scale j * reading (j + 1))) =
      reading 0 - (∏ i ∈ range N, scale i) * reading N := by
  calc
    _ = ∑ j ∈ range N, ((∏ i ∈ range j, scale i) * reading j -
        (∏ i ∈ range (j + 1), scale i) * reading (j + 1)) := by
      apply sum_congr rfl
      intro j _
      rw [prod_range_succ]
      ring
    _ = _ := by rw [sum_range_sub']; simp

/-- The centered cutoff potential in the normalization with weights
`max (1 / n - 1 / x) 0`. -/
def normalizedCenteredRamp (f : ℕ → ℝ) (c x : ℝ) : ℝ :=
  centeredRamp f c x / x

theorem normalizedCenteredRamp_eq_sum (f : ℕ → ℝ) (c : ℝ) {x : ℝ} (hx : 0 < x) :
    normalizedCenteredRamp f c x =
      (∑ n ∈ range (⌊x⌋₊ + 1), Λ n * f n * max (1 / n - 1 / x) 0) - c := by
  rw [normalizedCenteredRamp, centeredRamp_eq_sum, sub_div, mul_div_cancel_right₀ _ hx.ne',
    sum_div]
  congr 1
  apply sum_congr rfl
  intro n _
  by_cases hn : n = 0
  · simp [hn]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [mul_div_assoc, ← max_div_div_right hx.le, zero_div]
  rw [show (x / (n : ℝ) - 1) / x = 1 / (n : ℝ) - 1 / x by
    field_simp]

/-- An arbitrary chain of cutoffs may be inserted into a single difference
provided that both the coefficients and their centering stay fixed. -/
theorem normalizedCenteredRamp_path (f : ℕ → ℝ) (c : ℝ) (x : ℕ → ℝ) (N : ℕ) :
    (∑ j ∈ range N, (normalizedCenteredRamp f c (x j) -
      normalizedCenteredRamp f c (x (j + 1)))) =
      normalizedCenteredRamp f c (x 0) - normalizedCenteredRamp f c (x N) := by
  simpa using weightedRemainder_sum (fun _ ↦ 1)
    (fun j ↦ normalizedCenteredRamp f c (x j)) N

/-- The existing dyadic cutoff score, with its original sign, is the
normalized successor potential minus the current potential. -/
theorem twoCutoffRamp_div_eq_sub (f : ℕ → ℝ) (c : ℝ) {x : ℝ} (hx : 0 < x) :
    twoCutoffRamp f x / x =
      normalizedCenteredRamp f c (2 * x) - normalizedCenteredRamp f c x := by
  rw [← twoCutoffRamp_cancels_center f c, normalizedCenteredRamp, normalizedCenteredRamp]
  field_simp [hx.ne']

theorem twoCutoffRamp_dyadic_sum (f : ℕ → ℝ) (c : ℝ) {x : ℝ} (hx : 0 < x) (N : ℕ) :
    (∑ j ∈ range N, twoCutoffRamp f ((2 : ℝ)^j * x) / ((2 : ℝ)^j * x)) =
      normalizedCenteredRamp f c ((2 : ℝ)^N * x) - normalizedCenteredRamp f c x := by
  calc
    _ = ∑ j ∈ range N, (normalizedCenteredRamp f c ((2 : ℝ)^(j + 1) * x) -
        normalizedCenteredRamp f c ((2 : ℝ)^j * x)) := by
      apply sum_congr rfl
      intro j _
      rw [twoCutoffRamp_div_eq_sub f c (by positivity), pow_succ']
      simp only [mul_assoc]
    _ = _ := by
      simpa using sum_range_sub
        (fun j ↦ normalizedCenteredRamp f c ((2 : ℝ)^j * x)) N

/-- A one-sided power bound on the original scores grows into a geometric
sum after normalization, with the last cutoff retained explicitly. -/
theorem twoCutoffRamp_dyadic_sub_le (f : ℕ → ℝ) (c : ℝ) {x : ℝ} (hx : 0 < x)
    (N : ℕ) (C : ℝ) {β : ℝ} (hβ : β < 1)
    (h : ∀ j < N, twoCutoffRamp f ((2 : ℝ)^j * x) ≤ C * ((2 : ℝ)^j * x)^β) :
    normalizedCenteredRamp f c ((2 : ℝ)^N * x) - normalizedCenteredRamp f c x ≤
      C * x^(β - 1) * ((1 - ((2 : ℝ)^(β - 1))^N) / (1 - (2 : ℝ)^(β - 1))) := by
  let q := (2 : ℝ)^(β - 1)
  have hq : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hβ)
  rw [← twoCutoffRamp_dyadic_sum f c hx]
  change _ ≤ C * x^(β - 1) * ((1 - q^N) / (1 - q))
  have hgeom : (1 - q^N) / (1 - q) = ∑ j ∈ range N, q^j := by
    exact (div_eq_iff (sub_ne_zero.mpr hq.ne.symm)).2 (geom_sum_mul_neg q N).symm
  rw [hgeom, mul_sum]
  apply sum_le_sum
  intro j hj
  have hy : 0 < (2 : ℝ)^j * x := by positivity
  calc
    _ ≤ C * ((2 : ℝ)^j * x)^β / ((2 : ℝ)^j * x) :=
      div_le_div_of_nonneg_right (h j (mem_range.mp hj)) hy.le
    _ = C * x^(β - 1) * q^j := by
      rw [mul_div_assoc, ← Real.rpow_sub_one hy.ne', Real.mul_rpow (by positivity) hx.le,
        ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm (j : ℝ),
        Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
      ring

/-- Exact envelope for accumulated `log (2*x) / x` errors along any
finite run of doubling cutoffs. -/
theorem sum_dyadic_log_div (x : ℝ) (hx : 0 < x) (N : ℕ) :
    (∑ j ∈ range N, Real.log (2 * ((2 : ℝ)^j * x)) / ((2 : ℝ)^j * x)) =
      2 * Real.log (4 * x) / x -
        2 * Real.log (4 * ((2 : ℝ)^N * x)) / ((2 : ℝ)^N * x) := by
  let E (j : ℕ) : ℝ := 2 * Real.log (4 * ((2 : ℝ)^j * x)) / ((2 : ℝ)^j * x)
  have hstep (y : ℝ) (hy : 0 < y) :
      Real.log (2 * y) / y =
        2 * Real.log (4 * y) / y - 2 * Real.log (4 * (2 * y)) / (2 * y) := by
    have hfour : Real.log (4 * y) = Real.log 2 + Real.log (2 * y) := by
      rw [show 4 * y = 2 * (2 * y) by ring,
        Real.log_mul (by norm_num) (by positivity)]
    have height : Real.log (4 * (2 * y)) = Real.log 2 + Real.log (4 * y) := by
      rw [show 4 * (2 * y) = 2 * (4 * y) by ring,
        Real.log_mul (by norm_num) (by positivity)]
    rw [height, hfour]
    field_simp
    ring
  have hs (j : ℕ) :
      Real.log (2 * ((2 : ℝ)^j * x)) / ((2 : ℝ)^j * x) = E j - E (j + 1) := by
    dsimp only [E]
    rw [pow_succ', mul_assoc]
    exact hstep _ (by positivity)
  simp_rw [hs]
  simpa [E] using sum_range_sub' E N

#print axioms weightedRemainder_sum
#print axioms normalizedCenteredRamp_eq_sum
#print axioms normalizedCenteredRamp_path
#print axioms twoCutoffRamp_div_eq_sub
#print axioms twoCutoffRamp_dyadic_sum
#print axioms twoCutoffRamp_dyadic_sub_le
#print axioms sum_dyadic_log_div

end

end RampPrimeWindow
