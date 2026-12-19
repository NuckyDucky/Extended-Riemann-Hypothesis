import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
Determinant identities for the prime rotation test. The loss from a
second ordinate depends on the normalized column difference. The
inequalities hold without hypotheses on the zeta function.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.Rotation
open Complex
open scoped ComplexConjugate

def column (R y σ : ℝ) : ℝ := R^2 + y^2 + σ^2

def overlap (R y y' σ : ℝ) : ℝ :=
  ‖(R:ℂ)^2 + ((y:ℂ) - σ*I) * conj ((y':ℂ) - σ*I)‖^2 /
    (column R y σ * column R y' σ)

theorem determinant (R : ℝ) (q r : ℂ) :
    ‖(R:ℂ)^2 + q * conj r‖^2 =
      (R^2 + ‖q‖^2)*(R^2 + ‖r‖^2) - R^2*‖q-r‖^2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply]
  simp only [pow_two, add_re, add_im,
    mul_re, mul_im, conj_re, conj_im, ofReal_re, ofReal_im, sub_re, sub_im]
  ring

theorem length_sq (y σ : ℝ) :
    ‖(y:ℂ) - σ*I‖^2 = y^2 + σ^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp
  ring

theorem column_pos {R : ℝ} (hR : 0 < R) (y σ : ℝ) :
    0 < column R y σ := by unfold column; positivity

theorem overlap_eq {R : ℝ} (hR : 0 < R) (y y' σ : ℝ) :
    overlap R y y' σ =
      1 - R^2*(y-y')^2/(column R y σ * column R y' σ) := by
  have h₁ := column_pos hR y σ
  have h₂ := column_pos hR y' σ
  rw [overlap, determinant, length_sq, length_sq, sub_sub_sub_cancel_right,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs, sub_div]
  have h : (R^2+(y^2+σ^2)) * (R^2+(y'^2+σ^2)) = column R y σ * column R y' σ := by
    unfold column; ring
  rw [h, div_self (mul_pos h₁ h₂).ne']

theorem column_angle {R : ℝ} (θ : ℝ) (hc : Real.cos θ ≠ 0) :
    (R^2 + (R*Real.tan θ)^2) * Real.cos θ ^ 2 = R^2 := by
  rw [Real.tan_eq_sin_div_cos]
  have h := Real.sin_sq_add_cos_sq θ
  field_simp
  nlinarith [congrArg ((R^2)*·) h]

theorem loss_angle {R : ℝ} (hR : 0 < R) {θ φ : ℝ}
    (hc : Real.cos θ ≠ 0) (hc' : Real.cos φ ≠ 0) :
    R^2*(R*Real.tan θ-R*Real.tan φ)^2 /
      ((R^2+(R*Real.tan θ)^2)*(R^2+(R*Real.tan φ)^2)) =
      Real.sin (θ-φ)^2 := by
  rw [div_eq_iff (by positivity)]
  apply mul_right_cancel₀ (show (Real.cos θ)^2 * (Real.cos φ)^2 ≠ 0 by positivity)
  calc
    _ = (Real.sin (θ-φ))^2 * (R^2 * R^2) := by
      rw [Real.sin_sub, Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
      field_simp
    _ = _ := by
      have ht := congrArg₂ (· * ·) (column_angle (R:=R) θ hc) (column_angle (R:=R) φ hc')
      rw [← ht]
      ring

theorem overlap_bound {R σ : ℝ} (hR : 0 < R) (hs : σ^2 ≤ R^2)
    {θ φ : ℝ} (hc : Real.cos θ ≠ 0) (hc' : Real.cos φ ≠ 0) :
    overlap R (R*Real.tan θ) (R*Real.tan φ) σ ≤ 1 - Real.sin (θ-φ)^2/4 := by
  rw [overlap_eq hR, ← loss_angle hR hc hc']
  apply sub_le_sub_left
  rw [div_div, div_le_div_iff₀ (by positivity)
    (mul_pos (column_pos hR _ _) (column_pos hR _ _))]
  have h (v : ℝ) : column R v σ ≤ 2 * (R^2+v^2) := by
    unfold column
    nlinarith [sq_nonneg v]
  have ht := mul_le_mul (h (R*Real.tan θ)) (h (R*Real.tan φ))
    (column_pos hR _ _).le (by positivity)
  nlinarith only [mul_le_mul_of_nonneg_left ht
    (show 0 ≤ R^2*(R*Real.tan θ-R*Real.tan φ)^2 by positivity)]

theorem overlap_exp {R σ : ℝ} (hR : 0 < R) (hs : σ^2 ≤ R^2)
    {θ φ : ℝ} (hc : Real.cos θ ≠ 0) (hc' : Real.cos φ ≠ 0) (d : ℕ) :
    overlap R (R*Real.tan θ) (R*Real.tan φ) σ ^ d ≤
      Real.exp (-(d:ℝ) * Real.sin (θ-φ)^2 / 4) := by
  have h : 0 ≤ overlap R (R*Real.tan θ) (R*Real.tan φ) σ := by
    unfold overlap column
    positivity
  have H := (overlap_bound hR hs hc hc').trans
    (show 1 - Real.sin (θ-φ)^2/4 ≤ Real.exp (-(Real.sin (θ-φ)^2/4)) by
      linarith only [Real.add_one_le_exp (-(Real.sin (θ-φ)^2/4))])
  rw [show -(d:ℝ) * Real.sin (θ-φ)^2 / 4 =
    d * (-(Real.sin (θ-φ)^2/4)) by ring, Real.exp_natCast_mul]
  exact pow_le_pow_left₀ h H d

end FieldTarget.CylinderThesis.Rotation
