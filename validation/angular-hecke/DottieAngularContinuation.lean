import DottieAngularVariation
import Mathlib.NumberTheory.LSeries.Injectivity
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.Analysis.Complex.Convex

/-! The infinite Dirichlet series of the actual marked norm coefficients, and
what its analytic continuation inherits on the Dottie circle. -/

namespace GaussianAngular73.DottieOrbit.DepthSix.Mellin

open Complex Filter Set
open scoped Topology
noncomputable section

def angularCoefficient (n : ℕ) : ℂ := raw n / (n : ℂ)^2

theorem angular_series_summable {s : ℂ} (hs : 2 < s.re) :
    LSeriesSummable angularCoefficient s := by
  refine LSeriesSummable_of_le_const_mul_rpow hs ⟨1, fun n hn => ?_⟩
  have hpos : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have h := raw_bound n
  simp only [angularCoefficient, norm_div, norm_pow, Complex.norm_natCast,
    show (2:ℝ)-1=1 by norm_num, Real.rpow_one, one_mul]
  apply (div_le_iff₀ (sq_pos_of_pos hpos)).mpr
  calc ‖raw n‖ ≤ (n:ℝ)^3 := h
       _ = _ := by ring

/-- An eventually constant Dirichlet series on the real axis would have
only its norm-one coefficient. The actual coefficient at 73 excludes that. -/
theorem angular_series_not_eventually_constant (v : ℂ) :
    ¬ ((fun x : ℝ => LSeries angularCoefficient (x:ℂ)) =ᶠ[atTop] (fun _ => v)) := by
  intro flat
  have hA := angular_series_summable (s := (3:ℂ)) (by norm_num)
  have hD : LSeriesSummable LSeries.delta (3:ℂ) := by
    apply LSeriesSummable_of_bounded_of_one_lt_re (m := 1) _ (by norm_num)
    intro n _
    by_cases hn : n=1 <;> simp [LSeries.delta, hn]
  have e := LSeries.eq_of_LSeries_eventually_eq
    (hA.abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_top _))
    ((hD.smul v).abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_top _))
    (g := v • LSeries.delta) (n := 73) (by
      simpa only [LSeries_smul, LSeries_delta, Pi.one_apply, mul_one] using flat)
    (by decide)
  simp only [Pi.smul_apply, smul_eq_mul, LSeries.delta, if_neg (by decide : (73:ℕ) ≠ 1),
    mul_zero, angularCoefficient, raw_at_73] at e
  norm_num [Complex.ext_iff, Complex.div_im, Complex.div_re, Complex.mul_im,
    Complex.mul_re, Complex.normSq_apply] at e

private theorem real_varies_in_domain {U : Set ℂ} {F : ℂ → ℂ}
    (hol : AnalyticOnNhd ℂ F U) (connected : IsPreconnected U)
    (ray : ∀ᶠ x : ℝ in atTop, (x:ℂ) ∈ U)
    (agrees : (fun x : ℝ => F (x:ℂ)) =ᶠ[atTop] fun x => LSeries angularCoefficient (x:ℂ))
    (c : ℂ) {r : ℝ} (hr : 0 < r) (inside : Metric.ball c r ⊆ U) :
    ∃ u ∈ Metric.ball c r, ∃ v ∈ Metric.ball c r, (F u).re < (F v).re := by
  by_contra! h
  have hc := Metric.mem_ball_self hr (x := c)
  have same (z : ℂ) (hz : z ∈ Metric.ball c r) : (F z).re = (F c).re :=
    (h c hc z hz).antisymm (h z hz c hc)
  obtain ⟨b,hb⟩ := (hol.mono inside).eq_const_of_re_eq_const same
    Metric.isOpen_ball (Metric.isConnected_ball hr)
  have he : F =ᶠ[𝓝 c] (fun _ => b) :=
    Filter.mem_of_superset (Metric.ball_mem_nhds c hr) hb
  have everywhere := hol.eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_const connected (inside hc) he
  apply angular_series_not_eventually_constant b
  filter_upwards [ray, agrees] with x hx hx'
  exact hx'.symm.trans (everywhere hx)

/-- On its right half-plane the actual infinite sum has variable real part,
without providing any continuation or making any assumption on zeros. -/
theorem angular_series_right_disk (c : ℂ) {r : ℝ} (hr : 0 < r)
    (inside : Metric.ball c r ⊆ {w : ℂ | 2 < w.re}) :
    ∃ u ∈ Metric.ball c r, ∃ v ∈ Metric.ball c r,
      (LSeries angularCoefficient u).re < (LSeries angularCoefficient v).re := by
  refine real_varies_in_domain ((LSeries_analyticOnNhd angularCoefficient).mono ?_)
    (convex_halfSpace_re_gt 2).isPreconnected ?_ Filter.EventuallyEq.rfl c hr inside
  · intro z hz
    change 2 < z.re at hz
    let a : ℝ := (2+z.re)/2
    have h : 2 < (a:ℂ).re := by dsimp [a]; linarith
    apply (angular_series_summable h).abscissaOfAbsConv_le.trans_lt
    exact EReal.coe_lt_coe_iff.mpr (by dsimp [a]; linarith)
  · exact (eventually_gt_atTop (2:ℝ)).mono fun x hx => by simpa using hx

/-- On the positive half-plane the continuation is specified only by
holomorphicity and agreement with the true angular series far to the right.
A fixed positive spread in the real readings survives every discarded
initial segment of powers of the Gaussian prime above 73. -/
theorem continuation_power_spread {F : ℂ → ℂ}
    (hol : AnalyticOnNhd ℂ F {w : ℂ | 0 < w.re})
    (agrees : (fun x : ℝ => F (x:ℂ)) =ᶠ[atTop] fun x => LSeries angularCoefficient (x:ℂ)) :
    ∃ d : ℝ, 0 < d ∧ ∀ N : ℕ, ∃ j ≥ N, ∃ k ≥ N,
      d < (F (point (primeMark^k))).re - (F (point (primeMark^j))).re := by
  have hr : 0 < radius := disk_parameters.2.2 ▸ by norm_num
  have inside : Metric.ball center radius ⊆ {w : ℂ | 0 < w.re} := by
    intro z hz
    have := (disk_bounds (Metric.ball_subset_closedBall hz)).1
    change 0 < z.re
    linarith
  have ray : ∀ᶠ x : ℝ in atTop, (x:ℂ) ∈ {w : ℂ | 0 < w.re} :=
    (eventually_gt_atTop (0:ℝ)).mono fun x hx => by simpa using hx
  obtain ⟨u,hu,v,hv,hlt⟩ := real_varies_in_domain hol (convex_halfSpace_re_gt 0).isPreconnected
    ray agrees center hr inside
  let e : ℝ := ((F v).re-(F u).re)/4
  have hp : 0 < e := by dsimp [e]; linarith
  refine ⟨2*e, by positivity, fun N => ?_⟩
  have analytic : DifferentiableOn ℂ F (Complex.re ⁻¹' Ioo (0:ℝ) 1) :=
    hol.differentiableOn.mono fun _ h => h.1
  obtain ⟨j, hj, hlow⟩ := zero_forces_prime_read (axis := -I)
    (analytic.sub_const (F u)) (Metric.ball_subset_closedBall hu) (sub_self _) N hp
  obtain ⟨k, hk, hhigh⟩ := zero_forces_prime_read (axis := I)
    (analytic.sub_const (F v)) (Metric.ball_subset_closedBall hv) (sub_self _) N hp
  change -e < (-I * (F (point (primeMark^j))-F u)).im at hlow
  change -e < (I * (F (point (primeMark^k))-F v)).im at hhigh
  simp [Complex.mul_im] at hlow hhigh
  refine ⟨j,hj,k,hk,?_⟩
  dsimp [e] at *
  linarith

#print axioms angular_series_summable
#print axioms angular_series_not_eventually_constant
#print axioms angular_series_right_disk
#print axioms continuation_power_spread

end
end GaussianAngular73.DottieOrbit.DepthSix.Mellin
