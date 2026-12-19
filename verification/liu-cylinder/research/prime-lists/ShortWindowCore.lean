import Mathlib

/-!
A positive kernel bounds any probe that it dominates. Removing the signed
average gives the same lower bound for both signs, at one translation.
The analytic construction of the probe and its asymptotics are separate.
-/

noncomputable section
namespace FieldTarget.ShortWindow
open MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The two areas after integrating against a nonnegative density. -/
def pos (μ : Measure X) (g f : X → ℝ) : ℝ := ∫ v, g v * max (f v) 0 ∂μ

def neg (μ : Measure X) (g f : X → ℝ) : ℝ := ∫ v, g v * max (-f v) 0 ∂μ

theorem signed_decomposition {g f : X → ℝ} (hg : ∀ᵐ v ∂μ, 0 ≤ g v)
    (hf : Integrable (fun v => g v * f v) μ) :
    (∫ v, |g v * f v| ∂μ) = pos μ g f + neg μ g f ∧
    (∫ v, g v * f v ∂μ) = pos μ g f - neg μ g f := by
  have hp : Integrable (fun v => g v * max (f v) 0) μ := by
    refine hf.pos_part.congr ?_
    filter_upwards [hg] with v hv
    simp [mul_max_of_nonneg _ _ hv]
  have hn : Integrable (fun v => g v * max (-f v) 0) μ := by
    refine hf.neg.pos_part.congr ?_
    filter_upwards [hg] with v hv
    simp [mul_max_of_nonneg _ _ hv]
  unfold pos neg
  rw [← integral_add hp hn, ← integral_sub hp hn]
  constructor
  · apply integral_congr_ae
    filter_upwards [hg] with v hv
    rw [abs_mul, abs_of_nonneg hv, ← mul_add]
    rcases le_total 0 (f v) with h | h
    · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (neg_nonpos.mpr h), add_zero]
    · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_add]
  · apply integral_congr_ae
    filter_upwards with v
    rw [← mul_sub]
    rcases le_total 0 (f v) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]

/-- Even a rotating complex signal forces a simultaneous lower bound
on both real areas, after paying for the signed average once. -/
theorem probe_le_twice_join {g f : X → ℝ} {h : X → ℂ} {C : ℝ}
    (hg : ∀ᵐ v ∂μ, 0 ≤ g v)
    (hh : ∀ᵐ v ∂μ, ‖h v‖ ≤ C * g v)
    (hf : Integrable (fun v => g v * f v) μ)
    (hi : Integrable (fun v => h v * (f v : ℂ)) μ) :
    ‖∫ v, h v * (f v : ℂ) ∂μ‖ - C * |∫ v, g v * f v ∂μ| ≤
      2 * C * min (pos μ g f) (neg μ g f) := by
  have hb : ‖∫ v, h v * (f v : ℂ) ∂μ‖ ≤ C * ∫ v, |g v * f v| ∂μ := by
    rw [← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans (integral_mono_ae hi.norm
      (hf.abs.const_mul C) ?_)
    filter_upwards [hg, hh] with v hv hd
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hv,
      ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hd (abs_nonneg _)
  obtain ⟨habs, hsum⟩ := signed_decomposition hg hf
  rw [habs] at hb
  rw [hsum]
  rcases le_total (pos μ g f) (neg μ g f) with hp | hn
  · rw [min_eq_left hp, abs_of_nonpos (sub_nonpos.mpr hp)]
    linarith only [hb]
  · rw [min_eq_right hn, abs_of_nonneg (sub_nonneg.mpr hn)]
    linarith only [hb]

end FieldTarget.ShortWindow
