import RampLogMellin
import Mathlib.Algebra.BigOperators.Module

/-! A difference of ramps at two cutoff scales cancels linear centering.
The resulting weight is a nonnegative average of prefixes on the dyadic window. -/

namespace RampPrimeWindow

open Finset
open scoped ArithmeticFunction.vonMangoldt

noncomputable section

/-- The weight for an index with cutoff-to-index ratio `t`. -/
def twoCutoffWeight (t : ℝ) : ℝ :=
  min (1 / 2) (max (t - 1 / 2) 0)

theorem twoCutoffWeight_eq (t : ℝ) :
    (1 / 2) * max (2 * t - 1) 0 - max (t - 1) 0 = twoCutoffWeight t := by
  unfold twoCutoffWeight
  by_cases hlo : t ≤ 1 / 2
  · rw [max_eq_right (by linarith : 2 * t - 1 ≤ 0), max_eq_right (by linarith : t - 1 ≤ 0),
      max_eq_right (by linarith : t - 1 / 2 ≤ 0), min_eq_right (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    ring
  by_cases hhi : t ≤ 1
  · rw [max_eq_left (by linarith : 0 ≤ 2 * t - 1), max_eq_right (by linarith : t - 1 ≤ 0),
      max_eq_left (by linarith : 0 ≤ t - 1 / 2), min_eq_right (by linarith : t - 1 / 2 ≤ 1 / 2)]
    ring
  · rw [max_eq_left (by linarith : 0 ≤ 2 * t - 1), max_eq_left (by linarith : 0 ≤ t - 1),
      max_eq_left (by linarith : 0 ≤ t - 1 / 2), min_eq_left (by linarith : 1 / 2 ≤ t - 1 / 2)]
    ring

theorem twoCutoffWeight_bounds (t : ℝ) : 0 ≤ twoCutoffWeight t ∧ twoCutoffWeight t ≤ 1 / 2 :=
  ⟨le_min (by norm_num) (le_max_right _ _), min_le_left _ _⟩

theorem twoCutoffWeight_mono : Monotone twoCutoffWeight := fun _ _ h ↦
  min_le_min_left _ (max_le_max_right _ (sub_le_sub_right h _))

theorem twoCutoffWeight_of_le_half {t : ℝ} (h : t ≤ 1 / 2) :
    twoCutoffWeight t = 0 := by
  rw [twoCutoffWeight, max_eq_right (sub_nonpos.mpr h), min_eq_right (by norm_num : (0 : ℝ) ≤ 1 / 2)]

theorem twoCutoffWeight_of_one_le {t : ℝ} (h : 1 ≤ t) :
    twoCutoffWeight t = 1 / 2 := by
  unfold twoCutoffWeight
  exact min_eq_left ((by linarith : (1 / 2 : ℝ) ≤ t - 1 / 2).trans (le_max_left _ _))

def twoCutoffRamp (f : ℕ → ℝ) (x : ℝ) : ℝ :=
  (1 / 2) * centeredRamp f 0 (2 * x) - centeredRamp f 0 x

theorem twoCutoffRamp_cancels_center (f : ℕ → ℝ) (c x : ℝ) :
    (1 / 2) * centeredRamp f c (2 * x) - centeredRamp f c x = twoCutoffRamp f x := by
  simp only [twoCutoffRamp, centeredRamp, zero_mul, sub_zero]
  ring

theorem centeredRamp_vanish_before_two (f : ℕ → ℝ) {x : ℝ} (hx : x ≤ 2) :
    centeredRamp f 0 x = 0 := by
  simp only [centeredRamp_eq_sum, zero_mul, sub_zero]
  apply sum_eq_zero
  intro n _
  rcases lt_or_ge n 2 with hn | hn
  · interval_cases n <;> simp
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hncast : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hr : x / n ≤ 1 := (div_le_iff₀ hnpos).2 (by simpa using hx.trans hncast)
  rw [max_eq_right (sub_nonpos.mpr hr), mul_zero]

theorem twoCutoffRamp_eq_sum (f : ℕ → ℝ) {x : ℝ} (hx : 0 ≤ x) :
    twoCutoffRamp f x =
      ∑ n ∈ range (⌊2 * x⌋₊ + 1), Λ n * f n * twoCutoffWeight (x / n) := by
  have hin : range (⌊x⌋₊ + 1) ⊆ range (⌊2 * x⌋₊ + 1) :=
    range_mono (Nat.succ_le_succ (Nat.floor_mono (by linarith)))
  have hExtend :
      (∑ n ∈ range (⌊x⌋₊ + 1), Λ n * f n * max (x / n - 1) 0) =
        ∑ n ∈ range (⌊2 * x⌋₊ + 1), Λ n * f n * max (x / n - 1) 0 := by
    apply sum_subset hin
    intro n _ hn
    have hnFloor : ⌊x⌋₊ < n := by
      simpa only [mem_range, Nat.lt_succ_iff, not_le] using hn
    have hnx : x < (n : ℝ) := (Nat.floor_lt hx).mp hnFloor
    have hr : x / n ≤ 1 := (div_le_iff₀ (hx.trans_lt hnx)).2 (by simpa using hnx.le)
    rw [max_eq_right (sub_nonpos.mpr hr), mul_zero]
  simp only [twoCutoffRamp, centeredRamp_eq_sum, zero_mul, sub_zero]
  rw [hExtend, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro n _
  rw [← twoCutoffWeight_eq, mul_div_assoc]
  ring

/-- Treat index zero as having the same weight as index one. Its
von Mangoldt coefficient vanishes. -/
def twoCutoffIndexWeight (x : ℝ) (n : ℕ) : ℝ :=
  twoCutoffWeight (x / (↑(max 1 n) : ℝ))

private theorem indexDenominator_pos (n : ℕ) : (0 : ℝ) < (↑(max 1 n) : ℝ) := by
  exact_mod_cast (zero_lt_one.trans_le (le_max_left 1 n))

theorem twoCutoffIndexWeight_antitone {x : ℝ} (hx : 0 ≤ x) :
    Antitone (twoCutoffIndexWeight x) := by
  intro m n h
  have hd : (↑(max 1 m) : ℝ) ≤ (↑(max 1 n) : ℝ) := by
    exact_mod_cast (max_le_max_left 1 h)
  exact twoCutoffWeight_mono (div_le_div_of_nonneg_left hx (indexDenominator_pos m) hd)

theorem twoCutoffIndexWeight_of_le {x : ℝ} {n : ℕ} (hx : 1 ≤ x) (hn : (n : ℝ) ≤ x) :
    twoCutoffIndexWeight x n = 1 / 2 := by
  have hd : (↑(max 1 n) : ℝ) ≤ x := by
    simpa only [Nat.cast_max, Nat.cast_one] using max_le hx hn
  exact twoCutoffWeight_of_one_le
    ((le_div_iff₀ (indexDenominator_pos n)).2 (by simpa only [one_mul] using hd))

private theorem twoCutoffIndexWeight_terminal (x : ℝ) :
    twoCutoffIndexWeight x (⌊2 * x⌋₊ + 1) = 0 := by
  let n := ⌊2 * x⌋₊ + 1
  have hfloor : 2 * x < (n : ℝ) := by
    simpa only [n, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (2 * x)
  have hd : (n : ℝ) ≤ (↑(max 1 n) : ℝ) := by exact_mod_cast le_max_right 1 n
  exact twoCutoffWeight_of_le_half
    ((div_le_iff₀ (indexDenominator_pos n)).2 (by linarith [hfloor.trans_le hd]))

theorem twoCutoffRamp_eq_prefix_average (f : ℕ → ℝ) {x : ℝ} (hx : 0 ≤ x) :
    twoCutoffRamp f x =
      ∑ n ∈ range (⌊2 * x⌋₊ + 1),
        (twoCutoffIndexWeight x n - twoCutoffIndexWeight x (n + 1)) *
          (∑ k ∈ range (n + 1), Λ k * f k) := by
  let N := ⌊2 * x⌋₊ + 1
  let w := twoCutoffIndexWeight x
  let a : ℕ → ℝ := fun n ↦ Λ n * f n
  have hweighted : twoCutoffRamp f x = ∑ n ∈ range N, w n • a n := by
    rw [twoCutoffRamp_eq_sum f hx]
    apply sum_congr rfl
    intro n _
    rcases n with _ | n
    · simp [a]
    · rw [smul_eq_mul]
      simp only [w, a, twoCutoffIndexWeight, max_eq_right (by omega : 1 ≤ n + 1)]
      ring
  have hlast : w N = 0 := twoCutoffIndexWeight_terminal x
  have hfull : (∑ n ∈ range (N + 1), w n • a n) = ∑ n ∈ range N, w n • a n := by
    rw [sum_range_succ, hlast, zero_smul, add_zero]
  rw [hweighted, ← hfull, sum_range_by_parts]
  simp only [Nat.add_sub_cancel, hlast, smul_eq_mul, zero_mul, zero_sub, ← sum_neg_distrib]
  apply sum_congr rfl
  intro n _
  ring

private theorem sum_weight_differences (w : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ range n, (w k - w (k + 1)) = w 0 - w n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [sum_range_succ, ih]
      ring

/-- An upper bound on all prefixes in the dyadic window supplies an upper
bound after smoothing. The coefficient mass of the average is one half. -/
theorem twoCutoffRamp_le_of_window_prefix_bound (f : ℕ → ℝ) {x B : ℝ}
    (hx : 1 ≤ x)
    (hB : ∀ n : ℕ, ⌊x⌋₊ ≤ n → n ≤ ⌊2 * x⌋₊ →
      (∑ k ∈ range (n + 1), Λ k * f k) ≤ B) :
    twoCutoffRamp f x ≤ B / 2 := by
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  let N := ⌊2 * x⌋₊ + 1
  let w := twoCutoffIndexWeight x
  have hW : ∑ n ∈ range N, (w n - w (n + 1)) = 1 / 2 := by
    have hzero : w 0 = 1 / 2 :=
      twoCutoffIndexWeight_of_le (n := 0) hx (by simpa only [Nat.cast_zero] using hx0)
    have hlast : w N = 0 := twoCutoffIndexWeight_terminal x
    rw [sum_weight_differences, hzero, hlast, sub_zero]
  rw [twoCutoffRamp_eq_prefix_average f hx0]
  calc
    _ ≤ ∑ n ∈ range N, (w n - w (n + 1)) * B := by
      apply sum_le_sum
      intro n hn
      by_cases h : n < ⌊x⌋₊
      · have hfloor : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0
        have hnext : ((n + 1 : ℕ) : ℝ) ≤ x :=
          (Nat.cast_le.mpr (Nat.succ_le_of_lt h)).trans hfloor
        have hhere : (n : ℝ) ≤ x :=
          (Nat.cast_le.mpr (Nat.le_succ n)).trans hnext
        simp [w, twoCutoffIndexWeight_of_le hx hhere, twoCutoffIndexWeight_of_le hx hnext]
      · exact mul_le_mul_of_nonneg_left
          (hB n (le_of_not_gt h) (Nat.lt_succ_iff.mp (mem_range.mp hn)))
          (sub_nonneg.mpr (twoCutoffIndexWeight_antitone hx0 (Nat.le_succ n)))
    _ = B / 2 := by rw [← sum_mul, hW]; ring

#print axioms twoCutoffWeight_eq
#print axioms twoCutoffRamp_cancels_center
#print axioms centeredRamp_vanish_before_two
#print axioms twoCutoffRamp_eq_sum
#print axioms twoCutoffRamp_eq_prefix_average
#print axioms twoCutoffRamp_le_of_window_prefix_bound

end
end RampPrimeWindow
