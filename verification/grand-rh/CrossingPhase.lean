import Mathlib

/-!
# Logarithmic recovery at a real crossing

The derivative at a crossing needs continuity of the unknown phase only.
Neither differentiability of the underlying complex signal nor separate
derivatives of the two log magnitudes are assumed.
-/

noncomputable section
open Filter Topology
namespace GrandRH.Phase

def a (r Z : ℂ) := Complex.exp (-r * Z)
def b (Z : ℂ) := Complex.exp (-Z)

theorem log_b (Z : ℂ) : Real.log ‖b Z‖ = -Z.re := by
  rw [b, Complex.norm_exp, Real.log_exp, Complex.neg_re]

theorem residual (r Z : ℂ) :
    Real.log ‖a r Z‖ - r.re * Real.log ‖b Z‖ = r.im * Z.im := by
  rw [log_b, a, Complex.norm_exp, Real.log_exp, Complex.mul_re,
    Complex.neg_re, Complex.neg_im]
  ring

theorem recover (r Z : ℂ) (hv : r.im ≠ 0) :
    (Real.log ‖a r Z‖ - r.re * Real.log ‖b Z‖) / r.im = Z.im := by
  rw [residual]
  exact (div_eq_iff hv).mpr (mul_comm _ _)

/-- A zero of the first factor removes the need to differentiate the second. -/
theorem zero_product {f g : ℝ → ℝ} {w t : ℝ}
    (h0 : f t = 0) (hf : HasDerivAt f w t) (hg : ContinuousAt g t) :
    HasDerivAt (fun q => f q * g q) (w * g t) t := by
  apply hasDerivAt_iff_tendsto_slope.mpr
  have hs : slope (fun q => f q * g q) t = fun q => slope f t q * g q := by
    funext q
    rw [slope_def_field, slope_def_field, h0]
    ring
  rw [hs]
  exact hf.tendsto_slope.mul (hg.tendsto.mono_left nhdsWithin_le_nhds)

theorem crossing {r Z : ℝ → ℂ} {w t : ℝ}
    (h0 : (r t).im = 0) (hr : HasDerivAt (fun q => (r q).im) w t)
    (hZ : ContinuousAt Z t) :
    HasDerivAt (fun q => Real.log ‖a (r q) (Z q)‖ - (r q).re * Real.log ‖b (Z q)‖)
      (w * (Z t).im) t := by
  simp only [residual]
  exact zero_product (g := fun q => (Z q).im) h0 hr
    (Complex.continuous_im.continuousAt.comp hZ)

theorem crossing_recover {r Z : ℝ → ℂ} {w t : ℝ}
    (h0 : (r t).im = 0) (hr : HasDerivAt (fun q => (r q).im) w t)
    (hZ : ContinuousAt Z t) (hw : w ≠ 0) :
    deriv (fun q => Real.log ‖a (r q) (Z q)‖ - (r q).re * Real.log ‖b (Z q)‖) t / w =
      (Z t).im := by
  rw [(crossing h0 hr hZ).deriv]
  exact (div_eq_iff hw).mpr (mul_comm _ _)

/-- A and B are measured logarithms. The multiplier r is taken as exact. -/
theorem error_bound (r Z : ℂ) (hv : r.im ≠ 0) {A B ε δ : ℝ}
    (hA : |A - Real.log ‖a r Z‖| ≤ ε) (hB : |B - Real.log ‖b Z‖| ≤ δ) :
    |(A - r.re * B) / r.im - Z.im| ≤ (ε + |r.re| * δ) / |r.im| := by
  rw [show (A - r.re * B) / r.im - Z.im =
    ((A - Real.log ‖a r Z‖) - r.re * (B - Real.log ‖b Z‖)) / r.im by
      rw [show A - Real.log ‖a r Z‖ - r.re * (B - Real.log ‖b Z‖) =
        (A - r.re * B) - (Real.log ‖a r Z‖ - r.re * Real.log ‖b Z‖) by ring,
        sub_div (A - r.re * B), recover r Z hv], abs_div]
  apply div_le_div_of_nonneg_right _ (abs_nonneg _)
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  exact add_le_add hA (mul_le_mul_of_nonneg_left hB (abs_nonneg _))

#print axioms log_b
#print axioms residual
#print axioms recover
#print axioms zero_product
#print axioms crossing
#print axioms crossing_recover
#print axioms error_bound
end GrandRH.Phase
