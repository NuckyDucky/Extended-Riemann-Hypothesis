import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Liu, pp. 146, 149 and 154. Exact bin identities, local and global
bounds for the quartic correction, and the tail omitted by a truncated
binomial translation. No quadrature or line-mass estimates are assumed here. -/

open Finset

namespace QuarticModel.LiuMoments

variable {ι κ : Type*}

/-- Page 146, the scaled residual on a centered interval. -/
theorem centered_quartic {y h : ℝ} (hy : |y| ≤ h) :
    |8*y^4 - 8*h^2*y^2 + h^4| ≤ h^4 := by
  have hy' : y^2 ≤ h^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hy 2
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (2*y^2-h^2)],
    by nlinarith [mul_nonneg (sq_nonneg y) (sub_nonneg.mpr hy')]⟩

/-- Page 149, with 128 clearing the denominators of all four coefficients. -/
def predict128 (w : ℤ) (A : ℕ → ℤ) : ℤ :=
  256*w*A 3 - 160*w^2*A 2 + 32*w^3*A 1 - w^4*A 0

def moment (s : Finset ι) (a u : ι → ℤ) (k : ℕ) : ℤ :=
  ∑ i ∈ s, a i * (u i)^k

/-- The 128 is exactly 8 times 2^4 from the shifted coordinate 2u-w.
The same bound includes the singleton case w = 0. -/
theorem shifted_quartic {u w : ℤ} (hu : 0 ≤ u) (hw : u ≤ w) :
    |128*u^4 - predict128 w (fun j ↦ u^j)| ≤ w^4 := by
  have h : |2*(u:ℝ) - w| ≤ (w:ℝ) := by
    have h₁ : (0:ℝ) ≤ u := by exact_mod_cast hu
    have h₂ : (u:ℝ) ≤ w := by exact_mod_cast hw
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hh := centered_quartic h
  have he : 128*u^4 - predict128 w (fun j ↦ u^j) =
      8*(2*u-w)^4 - 8*w^2*(2*u-w)^2 + w^4 := by unfold predict128; ring
  rw [he]
  exact_mod_cast hh

theorem local_correction (s : Finset ι) (a u : ι → ℤ) (w : ℤ)
    (hu : ∀ i ∈ s, 0 ≤ u i ∧ u i ≤ w) :
    |128 * moment s a u 4 - predict128 w (moment s a u)| ≤
      (∑ i ∈ s, |a i|) * w^4 := by
  have he : 128 * moment s a u 4 - predict128 w (moment s a u) =
      ∑ i ∈ s, a i * (128 * u i^4 - predict128 w (fun j ↦ u i^j)) := by
    simp only [moment, predict128, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  rw [he, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  exact sum_le_sum fun i hi ↦ by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (shifted_quartic (hu i hi).1 (hu i hi).2) (abs_nonneg _)

/-- A complex weighted sum of independently corrected bins, with division by 128
restored. Each complex weight may include the kernel and scaling of its bin. -/
theorem global_correction (b : Finset κ) (s : κ → Finset ι) (a u : κ → ι → ℤ) (w : κ → ℤ)
    (c : κ → ℂ) (hu : ∀ k ∈ b, ∀ i ∈ s k, 0 ≤ u k i ∧ u k i ≤ w k) :
    ‖(∑ k ∈ b, c k * (moment (s k) (a k) (u k) 4 : ℂ)) -
      ∑ k ∈ b, c k * (predict128 (w k) (moment (s k) (a k) (u k)):ℂ) / 128‖ ≤
      ∑ k ∈ b, ‖c k‖ * ((∑ i ∈ s k, |a k i|:ℤ):ℝ) * (w k:ℝ)^4 / 128 := by
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  apply sum_le_sum
  intro k hk
  let X := moment (s k) (a k) (u k) 4
  let Y := predict128 (w k) (moment (s k) (a k) (u k))
  let M := ∑ i ∈ s k, |a k i|
  have he : |((128*X-Y:ℤ):ℝ)| ≤ (M:ℝ) * (w k:ℝ)^4 := by
    exact_mod_cast local_correction (s k) (a k) (u k) (w k) (hu k hk)
  change ‖c k * (X:ℂ) - c k * (Y:ℂ) / 128‖ ≤ ‖c k‖ * (M:ℝ) * (w k:ℝ)^4 / 128
  rw [show c k * (X:ℂ) - c k * (Y:ℂ) / 128 = c k * ((128*X-Y:ℤ):ℂ) / 128
    by push_cast; ring, norm_div, norm_mul, Complex.norm_ofNat, ← Complex.ofReal_intCast,
    Complex.norm_real, Real.norm_eq_abs, mul_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he (norm_nonneg _)) (by norm_num)

/-- Page 154. The finite translation keeps orders through K. -/
def translated (A : ℕ → ℤ) (v : ℤ) (j K : ℕ) : ℤ :=
  ∑ r ∈ range (K+1), (j.choose r:ℤ) * v^(j-r) * A r

theorem translate_full (s : Finset ι) (a u : ι → ℤ) (v : ℤ) (j : ℕ) :
    moment s a (fun i ↦ u i + v) j = translated (moment s a u) v j j := by
  simp only [moment, translated, add_pow, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  apply sum_congr rfl
  intro i _
  ring

/-- For j > K this tail is missing from the local calculation unless
independent information on the higher local moments is available. -/
theorem translate_tail (s : Finset ι) (a u : ι → ℤ) (v : ℤ) {j K : ℕ} (hk : K ≤ j) :
    moment s a (fun i ↦ u i + v) j - translated (moment s a u) v j K =
      ∑ r ∈ Ico (K+1) (j+1), (j.choose r:ℤ) * v^(j-r) * moment s a u r := by
  rw [translate_full, translated, translated, sum_Ico_eq_sub _ (Nat.succ_le_succ hk)]

/-- Combining first and correcting is not generally valid. Translating the
corrected fourth moment with exact lower moments preserves its error exactly. -/
theorem translate_four (s : Finset ι) (a u : ι → ℤ) (v w : ℤ) :
    128 * moment s a (fun i ↦ u i + v) 4 -
      (128 * translated (moment s a u) v 4 3 + predict128 w (moment s a u)) =
    128 * moment s a u 4 - predict128 w (moment s a u) := by
  rw [translate_full, translated, translated, sum_range_succ]
  simp only [Nat.choose_self, Nat.sub_self, pow_zero]
  ring

private def leftCounts (i : ℕ) : ℤ := if i = 2 then 6 else if i = 0 ∨ i = 4 then 1 else 0
private def rightCounts (i : ℕ) : ℤ := if i = 1 ∨ i = 3 then 4 else 0

/-- Positive-mass cells on 0,...,4 with equal orders 0,...,3 and different
fourth moments. The common corrected prediction is an approximation. -/
theorem indistinguishable_four :
    let A := moment (range 5) leftCounts (fun n ↦ n)
    let B := moment (range 5) rightCounts (fun n ↦ n)
    (∀ j ∈ range 4, A j = B j) ∧ predict128 4 A = predict128 4 B ∧ A 4 - B 4 = 24 := by
  decide +kernel

#print axioms centered_quartic
#print axioms local_correction
#print axioms global_correction
#print axioms translate_tail
#print axioms translate_four
#print axioms indistinguishable_four

end QuarticModel.LiuMoments
