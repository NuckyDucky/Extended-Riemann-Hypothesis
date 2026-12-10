import LiuRieszPrefixControl
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.Harmonic.Bounds

namespace FieldTarget.LiuStepFive

open Finset NumberField
open scoped Classical
noncomputable section

private theorem harmonic_sum_Icc (N : ℕ) : (∑ n ∈ Icc 1 N, ((n:ℝ)⁻¹)) = (harmonic N : ℝ) := by
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]

/-- The unit coefficient supplies the main term with a uniform floor error at real cutoffs. -/
theorem unit_riesz_reading_error {x : ℝ} (hx : 1 ≤ x) :
    |rieszReading (fun _ ↦ 1) x - x*(Real.log x - 1 + Real.eulerMascheroniConstant)| ≤ 3 := by
  let N := ⌊x⌋₊
  have hN : 1 ≤ N := (Nat.le_floor_iff (by linarith : 0 ≤ x)).mpr (by simpa using hx)
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hlo : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hhi : x < (N:ℝ)+1 := Nat.lt_floor_add_one x
  have ha := (Real.eulerMascheroniSeq_lt_eulerMascheroniConstant N).le
  have hb := (Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' N).le
  simp only [Real.eulerMascheroniSeq, Real.eulerMascheroniSeq', ite_eq_right (by omega : N ≠ 0)] at ha hb
  have loglo := Real.log_le_log hn hlo
  have loghi := Real.log_le_log (by linarith : 0 < x) hhi.le
  have hgap : Real.log ((N:ℝ)+1) - Real.log N ≤ 1/(N:ℝ) := by
    rw [← Real.log_div (by positivity) hn.ne']
    have v := Real.log_le_sub_one_of_pos (div_pos (by positivity : 0 < (N:ℝ)+1) hn)
    linarith only [v, show ((N:ℝ)+1)/(N:ℝ)-1 = 1/(N:ℝ) by field_simp; ring]
  have interval : |(harmonic N:ℝ) - Real.log x - Real.eulerMascheroniConstant| ≤ 1/(N:ℝ) := by
    rw [abs_le]
    constructor <;> linarith
  have hscale : x * (1/(N:ℝ)) ≤ 2 := by
    rw [← mul_div_assoc, mul_one, div_le_iff₀ hn]
    have h1 : (1:ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have model : rieszReading (fun _ ↦ 1) x = x*(harmonic N : ℝ)-N := by
    rw [rieszReading, TauCeti.rieszSum_def, Complex.re_sum]
    calc _ = ∑ n ∈ Icc 1 N, (x*(n:ℝ)⁻¹-1) := by
               apply sum_congr rfl
               intro n _
               have eq : (x:ℂ)/(n:ℂ)-1 = ((x/(n:ℝ)-1 : ℝ):ℂ) := by push_cast; rfl
               rw [Complex.ofReal_one, one_mul, eq, Complex.ofReal_re, div_eq_mul_inv]
         _ = _ := by rw [sum_sub_distrib, ← mul_sum, harmonic_sum_Icc]; simp
  rw [model, show x*(harmonic N:ℝ)-N-x*(Real.log x-1+Real.eulerMascheroniConstant) =
      x*((harmonic N:ℝ)-Real.log x-Real.eulerMascheroniConstant)+(x-N) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ x), abs_of_nonneg (sub_nonneg.mpr hlo)]
  linarith only [(mul_le_mul_of_nonneg_left interval (by linarith : 0 ≤ x)).trans hscale,hhi.le]

private theorem fourCut_unit_error {Y : ℝ} (hY : 1 ≤ Y) :
    |fourCut (fun x ↦ rieszReading (fun _ ↦ 1) x - x*(Real.log x-1)) Y| ≤ 48 := by
  have h₁ := abs_le.mp (unit_riesz_reading_error hY)
  have h₂ := abs_le.mp (unit_riesz_reading_error (x := 2*Y) (by linarith))
  have h₅ := abs_le.mp (unit_riesz_reading_error (x := 5/4*Y) (by linarith))
  have h₇ := abs_le.mp (unit_riesz_reading_error (x := 7/4*Y) (by linarith))
  simp only [fourCut, abs_le]
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₅.1,h₅.2,h₇.1,h₇.2]

/-- A sharp coefficient prefix budget for the actual sequence guarantees a quantitative
error bound for the smoothed reading throughout its four real cutoffs. -/
theorem fourCut_accuracy_of_sharp_prefix (a : ℕ → ℝ) {Y κ B : ℝ} (hy : 1 ≤ Y) (hB : 0 ≤ B)
    (hp : ∀ j ≤ ⌊2*Y⌋₊+1, |∑ n ∈ range j, (a n - κ)| ≤ B) :
    |fourCut (fun x ↦ rieszReading a x - κ*x*(Real.log x-1)) Y| ≤ (8/5)*B + 48*|κ| := by
  have hy0 : 0 ≤ Y := by linarith
  have he := fourCut_abs_le_of_prefix (fun n ↦ a n-κ) hy0 hB hp
  have decomp : fourCut (fun x ↦ rieszReading a x - κ*x*(Real.log x-1)) Y =
      fourCut (rieszReading (fun n ↦ a n-κ)) Y +
      κ * fourCut (fun x ↦ rieszReading (fun _ ↦ 1) x - x*(Real.log x-1)) Y := by
    have lin : fourCut (rieszReading (fun n ↦ a n-κ)) Y =
        fourCut (rieszReading a) Y - κ * fourCut (rieszReading (fun _ ↦ 1)) Y := by
      simp only [fourCut_rieszReading _ hy0, one_mul, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun n _ ↦ by ring
    rw [lin]
    unfold fourCut
    ring
  rw [decomp]
  apply (abs_add_le _ _).trans
  rw [abs_mul, mul_comm 48]
  exact add_le_add he (mul_le_mul_of_nonneg_left (fourCut_unit_error hy) (abs_nonneg _))

/-- Apply the sharp-prefix route to the original moving-level split-prime count. -/
theorem eventually_split_count_of_sharp_prefix (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (A : ℝ) : ∀ᶠ Y : ℝ in Filter.atTop, ∀ (q : ℕ) [NeZero q] (κ B : ℝ),
      (q : ℝ) ≤ (Real.log Y)^A → 1/((Module.finrank ℚ K:ℝ)*q) ≤ κ → 0 ≤ B →
      (∀ j ≤ ⌊2*Y⌋₊+1, |∑ n ∈ range j, (splitResidueClass K q n - κ)| ≤ B) →
      (8/5)*B + 48*|κ| ≤ κ*Y/8 →
      κ/32 * (Y/Real.log Y) ≤ ((dyadicSplitPrimes K q Y).card : ℝ) ∧
      1/(32*(Module.finrank ℚ K : ℝ)) * (Y/(q*Real.log Y)) ≤ ((dyadicSplitPrimes K q Y).card : ℝ) := by
  filter_upwards [eventually_split_count_log_levels_of_combined_error K A, Filter.eventually_ge_atTop (1:ℝ)] with Y h hy
  intro q _ κ B hq hk hB hp hbudget
  apply h q κ hq hk
  exact (abs_le.mp ((fourCut_accuracy_of_sharp_prefix (splitResidueClass K q) hy hB hp).trans hbudget)).1

end
end FieldTarget.LiuStepFive

#print axioms FieldTarget.LiuStepFive.unit_riesz_reading_error
#print axioms FieldTarget.LiuStepFive.fourCut_accuracy_of_sharp_prefix
#print axioms FieldTarget.LiuStepFive.eventually_split_count_of_sharp_prefix
