import LiuDyadicSplitCount
import HistoricalRelativePrimeError
import Mathlib.Algebra.BigOperators.Module

namespace FieldTarget.LiuStepFive

open Finset NumberField
open scoped Classical
open private FieldTarget.HistoricalRelativePrimeError.relativeDedekindPrimePrefix_abs_error_sum from HistoricalRelativePrimeError

noncomputable section

def rieszReading (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  (TauCeti.rieszSum (fun n ↦ (a n : ℂ)) x).re

def fourCutWeight (Y : ℝ) (n : ℕ) : ℝ :=
  fourCut (fun x ↦ max (x / n - 1) 0) Y

/-- Every norm enters the combined reading with weight between zero and four fifths. -/
theorem fourCutWeight_bounds (Y : ℝ) (n : ℕ) :
    0 ≤ fourCutWeight Y n ∧ fourCutWeight Y n ≤ 4/5 := by
  simp only [fourCutWeight, fourCut, mul_div_assoc, max_def]
  split_ifs <;> constructor <;> linarith

theorem fourCutWeight_zero_of_le {Y : ℝ} {n : ℕ} (hn : (n : ℝ) ≤ Y) :
    fourCutWeight Y n = 0 := by
  rcases n.eq_zero_or_pos with rfl | hp
  · norm_num [fourCutWeight, fourCut]
  have h := (one_le_div (Nat.cast_pos.mpr hp : (0:ℝ)<n)).mpr hn
  simp only [fourCutWeight, fourCut, mul_div_assoc, max_def]
  split_ifs <;> linarith

/-- Exact finite four-cut reading for an arbitrary real sequence, including signed coefficients. -/
theorem fourCut_rieszReading (a : ℕ → ℝ) {Y : ℝ} (hy : 0 ≤ Y) :
    fourCut (rieszReading a) Y =
      ∑ n ∈ range (⌊2*Y⌋₊+1), a n * fourCutWeight Y n := by
  let N := ⌊2*Y⌋₊
  have hsum (x : ℝ) (hx : x ≤ 2*Y) : rieszReading a x =
      ∑ n ∈ Icc 1 N, a n * max (x/n-1) 0 := by
    rw [rieszReading, TauCeti.rieszSum_eq_sum_max_of_floor_le _ (Nat.floor_mono hx), Complex.re_sum]
    exact sum_congr rfl fun n _ ↦ by simp
  calc fourCut (rieszReading a) Y = ∑ n ∈ Icc 1 N, a n * fourCutWeight Y n := by
         simp only [fourCutWeight, fourCut, hsum _ (le_refl _),
           hsum (7/4*Y) (by linarith), hsum (5/4*Y) (by linarith), hsum Y (by linarith)]
         simp only [← sum_sub_distrib, mul_sum]
         exact sum_congr rfl fun n _ ↦ by ring
       _ = _ := by
         apply sum_subset
         · intro n hn
           exact mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hn).2)
         · intro n hn hnot
           have hnN : n ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hn)
           have hz : n = 0 := by by_contra h; exact hnot (mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr h,hnN⟩)
           simp [hz,fourCutWeight_zero_of_le (by simpa : ((0:ℕ):ℝ) ≤ Y)]

/-- Abel summation retains the actual signed prefix at each change of weight. -/
theorem fourCut_eq_prefix_differences (a : ℕ → ℝ) {Y : ℝ} (hy : 0 ≤ Y) :
    let N := ⌊2*Y⌋₊
    fourCut (rieszReading a) Y = fourCutWeight Y N * (∑ n ∈ range (N+1), a n) -
      ∑ j ∈ range N, (fourCutWeight Y (j+1)-fourCutWeight Y j) * (∑ n ∈ range (j+1), a n) := by
  dsimp only
  rw [fourCut_rieszReading a hy]
  simpa only [smul_eq_mul, Nat.add_sub_cancel, mul_comm (fourCutWeight Y _) (a _)] using
    Finset.sum_range_by_parts (fourCutWeight Y) a (⌊2*Y⌋₊+1)

private def rise (t : ℝ) : ℝ := max 0 (min (4/5) (4*(1-t)))
private def fall (t : ℝ) : ℝ := 4/5 - min (4/5) (max 0 (min t (4*(2*t-1))))

private theorem kernel_parts (t : ℝ) :
    4*((max (2*t-1) 0 - max (7/4*t-1) 0) - (max (5/4*t-1) 0 - max (t-1) 0)) =
      rise t - fall t := by
  unfold rise fall
  by_cases h2 : t ≤ 1/2
  · rw [max_eq_right (by linarith : 2*t-1 ≤ 0),
        max_eq_right (by linarith : 7/4*t-1 ≤ 0),
        max_eq_right (by linarith : 5/4*t-1 ≤ 0),
        max_eq_right (by linarith : t-1 ≤ 0),
        min_eq_left (by linarith : (4/5:ℝ) ≤ 4*(1-t)),
        max_eq_right (by linarith : 0 ≤ (4/5:ℝ)),
        min_eq_right (by linarith : 4*(2*t-1) ≤ t),
        max_eq_left (by linarith : 4*(2*t-1) ≤ 0),
        min_eq_right (by linarith : (0:ℝ) ≤ (4/5:ℝ))]
    ring
  · by_cases h7 : t ≤ 4/7
    · rw [max_eq_left (by linarith : 0 ≤ 2*t-1),
          max_eq_right (by linarith : 7/4*t-1 ≤ 0),
          max_eq_right (by linarith : 5/4*t-1 ≤ 0),
          max_eq_right (by linarith : t-1 ≤ 0),
          min_eq_left (by linarith : (4/5:ℝ) ≤ 4*(1-t)),
          max_eq_right (by linarith : 0 ≤ (4/5:ℝ)),
          min_eq_right (by linarith : 4*(2*t-1) ≤ t),
          max_eq_right (by linarith : 0 ≤ 4*(2*t-1)),
          min_eq_right (by linarith : 4*(2*t-1) ≤ (4/5:ℝ))]
      ring
    · by_cases h5 : t ≤ 4/5
      · rw [max_eq_left (by linarith : 0 ≤ 2*t-1),
            max_eq_left (by linarith : 0 ≤ 7/4*t-1),
            max_eq_right (by linarith : 5/4*t-1 ≤ 0),
            max_eq_right (by linarith : t-1 ≤ 0),
            min_eq_left (by linarith : (4/5:ℝ) ≤ 4*(1-t)),
            max_eq_right (by linarith : 0 ≤ (4/5:ℝ)),
            min_eq_left (by linarith : t ≤ 4*(2*t-1)),
            max_eq_right (by linarith : 0 ≤ t),
            min_eq_right (by linarith : t ≤ (4/5:ℝ))]
        ring
      · by_cases h1 : t ≤ 1
        · rw [max_eq_left (by linarith : 0 ≤ 2*t-1),
              max_eq_left (by linarith : 0 ≤ 7/4*t-1),
              max_eq_left (by linarith : 0 ≤ 5/4*t-1),
              max_eq_right (by linarith : t-1 ≤ 0),
              min_eq_right (by linarith : 4*(1-t) ≤ (4/5:ℝ)),
              max_eq_right (by linarith : 0 ≤ 4*(1-t)),
              min_eq_left (by linarith : t ≤ 4*(2*t-1)),
              max_eq_right (by linarith : 0 ≤ t),
              min_eq_left (by linarith : (4/5:ℝ) ≤ t)]
          ring
        · rw [max_eq_left (by linarith : 0 ≤ 2*t-1),
              max_eq_left (by linarith : 0 ≤ 7/4*t-1),
              max_eq_left (by linarith : 0 ≤ 5/4*t-1),
              max_eq_left (by linarith : 0 ≤ t-1),
              min_eq_right (by linarith : 4*(1-t) ≤ (4/5:ℝ)),
              max_eq_left (by linarith : 4*(1-t) ≤ 0),
              min_eq_left (by linarith : t ≤ 4*(2*t-1)),
              max_eq_right (by linarith : 0 ≤ t),
              min_eq_left (by linarith : (4/5:ℝ) ≤ t)]
          ring

/-- The endpoint plus the total variation of the weight is at most twice its maximum.
This controls signed prefixes through every floor crossing of the four real cuts. -/
theorem fourCutWeight_variation {Y : ℝ} (hY : 0 ≤ Y) (N : ℕ) :
    |fourCutWeight Y N| + ∑ j ∈ range N, |fourCutWeight Y (j+1)-fourCutWeight Y j| ≤ 8/5 := by
  let U (n : ℕ) := if n=0 then 0 else rise (Y/n)
  let V (n : ℕ) := if n=0 then 0 else fall (Y/n)
  have hu0 : U 0 = 0 := by simp [U]
  have hv0 : V 0 = 0 := by simp [V]
  have repr (n : ℕ) : fourCutWeight Y n = U n - V n := by
    rcases n.eq_zero_or_pos with rfl | hn
    · norm_num [fourCutWeight, fourCut, hu0, hv0]
    · simpa only [fourCutWeight, fourCut, mul_div_assoc, U, V, ite_eq_right hn.ne'] using kernel_parts (Y/n)
  have incr (j : ℕ) : U j ≤ U (j+1) ∧ V j ≤ V (j+1) := by
    rcases j.eq_zero_or_pos with rfl | hj
    · simp only [U, V, Nat.zero_add, one_ne_zero, ite_false, Nat.cast_one, div_one, rise, fall]
      exact ⟨le_max_left _ _, sub_nonneg.mpr (min_le_left _ _)⟩
    · have ht : Y/(j+1:ℕ) ≤ Y/j :=
        div_le_div_of_nonneg_left hY (Nat.cast_pos.mpr hj) (by exact_mod_cast Nat.le_succ j)
      simp only [U, V, ite_eq_right hj.ne', ite_eq_right (Nat.succ_ne_zero j), rise, fall]
      constructor
      · exact max_le_max_left _ (min_le_min_left _ (mul_le_mul_of_nonneg_left
          (sub_le_sub_left ht _) (by norm_num)))
      · exact sub_le_sub_left (min_le_min_left _ (max_le_max_left _ (min_le_min ht
          (mul_le_mul_of_nonneg_left (sub_le_sub_right (mul_le_mul_of_nonneg_left ht (by norm_num)) _) (by norm_num))))) _
  have hstep (j : ℕ) : |fourCutWeight Y (j+1)-fourCutWeight Y j| ≤
      (U (j+1)-U j) + (V (j+1)-V j) := by
    rw [repr, repr, abs_le]
    constructor <;> linarith only [(incr j).1,(incr j).2]
  have cap : U N ≤ 4/5 := by
    dsimp only [U]
    split
    · norm_num
    · exact max_le (by norm_num) (min_le_left _ _)
  have total := sum_le_sum (fun j (_ : j ∈ range N) ↦ hstep j)
  rw [sum_add_distrib, sum_range_sub U, sum_range_sub V, hu0, hv0] at total
  rw [abs_of_nonneg (fourCutWeight_bounds Y N).1, repr]
  linarith

/-- Any signed sharp-prefix error of size B contributes at most 8B/5 to the
combined Riesz error, independently of the window's height. -/
theorem fourCut_abs_le_of_prefix (a : ℕ → ℝ) {Y B : ℝ} (hy : 0 ≤ Y) (hB : 0 ≤ B)
    (hp : ∀ j ≤ ⌊2*Y⌋₊+1, |∑ n ∈ range j, a n| ≤ B) :
    |fourCut (rieszReading a) Y| ≤ (8/5)*B := by
  let N := ⌊2*Y⌋₊
  let w := fourCutWeight Y
  let A (j : ℕ) := ∑ n ∈ range j, a n
  rw [fourCut_eq_prefix_differences _ hy]
  calc |w N * A (N+1) - ∑ j ∈ range N, (w (j+1)-w j)*A (j+1)| ≤
      |w N| * B + ∑ j ∈ range N, |w (j+1)-w j| * B := by
        apply (abs_sub _ _).trans
        apply add_le_add
        · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hp _ le_rfl) (abs_nonneg _)
        · apply (abs_sum_le_sum_abs _ _).trans
          apply sum_le_sum
          intro j hj
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hp _ (by have := mem_range.mp hj; omega)) (abs_nonneg _)
    _ = (|w N| + ∑ j ∈ range N, |w (j+1)-w j|)*B := by rw [add_mul, sum_mul]
    _ ≤ (8/5)*B := mul_le_mul_of_nonneg_right (fourCutWeight_variation hy N) hB

/-- A residue mask, or any real mask of amplitude at most one, preserves the historical
relative higher-prime-power estimate through the actual four-cut reading. -/
theorem relative_fourCut_prime_power_error (K L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] {θ : ℝ} (hθ : 1/2 < θ) :
    ∃ D ≥ 0, ∀ Y : ℝ, 1 ≤ Y → ∀ mask : ℕ → ℝ, (∀ n, |mask n| ≤ 1) →
      |fourCut (rieszReading (fun n ↦ mask n * (numberFieldMangoldt K n - numberFieldMangoldt L n))) Y -
       fourCut (rieszReading (fun n ↦ mask n * relativeDedekindPrimeScore K L n)) Y| ≤
        (4/5)*D*Real.exp (θ*Real.log (⌊2*Y⌋₊ : ℕ)) := by
  obtain ⟨D,hD,h⟩ := FieldTarget.HistoricalRelativePrimeError.relativeDedekindPrimePrefix_abs_error_sum K L hθ
  refine ⟨D,hD,?_⟩
  intro Y hY mask hm
  have hy : 0 ≤ Y := by linarith
  let N := ⌊2*Y⌋₊
  have hn : 1 ≤ N := (Nat.le_floor_iff (by linarith : 0 ≤ 2*Y)).mpr (by norm_num; linarith)
  rw [fourCut_rieszReading _ hy, fourCut_rieszReading _ hy, ← sum_sub_distrib]
  calc _ ≤ ∑ n ∈ range (N+1), |mask n * (numberFieldMangoldt K n - numberFieldMangoldt L n) * fourCutWeight Y n -
                   mask n * relativeDedekindPrimeScore K L n * fourCutWeight Y n| := abs_sum_le_sum_abs _ _
       _ ≤ ∑ n ∈ range (N+1), (4/5) * |numberFieldMangoldt K n - numberFieldMangoldt L n - relativeDedekindPrimeScore K L n| := by
         apply sum_le_sum
         intro n _
         rw [← sub_mul, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg (fourCutWeight_bounds Y n).1]
         calc _ ≤ (1 * |numberFieldMangoldt K n - numberFieldMangoldt L n - relativeDedekindPrimeScore K L n|) * (4/5) :=
                    mul_le_mul (mul_le_mul_of_nonneg_right (hm n) (abs_nonneg _))
                      (fourCutWeight_bounds Y n).2 (fourCutWeight_bounds Y n).1 (by positivity)
              _ = _ := by ring
       _ ≤ _ := by rw [← mul_sum, mul_assoc]; exact mul_le_mul_of_nonneg_left (h N hn) (by norm_num)

end
end FieldTarget.LiuStepFive

#print axioms FieldTarget.LiuStepFive.fourCutWeight_bounds
#print axioms FieldTarget.LiuStepFive.fourCutWeight_zero_of_le
#print axioms FieldTarget.LiuStepFive.fourCut_rieszReading
#print axioms FieldTarget.LiuStepFive.fourCut_eq_prefix_differences
#print axioms FieldTarget.LiuStepFive.fourCutWeight_variation
#print axioms FieldTarget.LiuStepFive.fourCut_abs_le_of_prefix
#print axioms FieldTarget.LiuStepFive.relative_fourCut_prime_power_error
