import LiuAreaOrder
import Mathlib.Algebra.DualNumber
import Mathlib.Analysis.Calculus.LogDeriv

/-! The dual coefficient records the derivative in the direction of
the displacement from the chosen centre. It gives a multiplicity
reading and retains the angular dependence lost by taking norms. -/
noncomputable section
namespace FieldTarget.AreaReview

open Complex Filter Topology
open scoped DualNumber

variable {F G : ℂ → ℂ} {z : ℂ} {m : ℕ}

/-- First-order paint with an arbitrary complex tangent v. -/
def jet (F : ℂ → ℂ) (w v : ℂ) : DualNumber ℂ := ⟨F w, v * deriv F w⟩

theorem jet_mul {w : ℂ} (hf : DifferentiableAt ℂ F w)
    (hg : DifferentiableAt ℂ G w) (v : ℂ) :
    jet (F*G) w v = jet F w v * jet G w v := by
  apply TrivSqZeroExt.ext
  · rfl
  · rw [DualNumber.snd_mul]
    change v * deriv (F*G) w = F w * (v * deriv G w) + v * deriv F w * G w
    rw [deriv_mul hf hg]
    ring

def radial (F : ℂ → ℂ) (z w : ℂ) : ℂ :=
  (jet F w (w-z)).snd / (jet F w (w-z)).fst

/-- The quotient is observed in a punctured neighbourhood. At the
centre itself the ordinary value can vanish. -/
theorem radial_limit (hf : AnalyticAt ℂ F z) (ho : analyticOrderAt F z = m) :
    Tendsto (radial F z) (𝓝[≠] z) (𝓝 (m : ℂ)) := by
  obtain ⟨g,hg,hne,he⟩ := hf.analyticOrderAt_eq_natCast.mp ho
  have heq : F =ᶠ[𝓝 z] fun w => (w-z)^m * g w := by
    simpa only [smul_eq_mul, EventuallyEq] using he
  have hlog : ContinuousAt (logDeriv g) z :=
    hg.deriv.continuousAt.div hg.continuousAt hne
  have hcont : ContinuousAt (fun w => (m:ℂ) + (w-z)*logDeriv g w) z :=
    continuousAt_const.add ((continuousAt_id.sub continuousAt_const).mul hlog)
  have hlim : Tendsto (fun w => (m:ℂ) + (w-z)*logDeriv g w) (𝓝[≠] z) (𝓝 (m:ℂ)) := by
    simpa only [sub_self, zero_mul, add_zero] using hcont.tendsto.mono_left
      (nhdsWithin_le_nhds (s := {z}ᶜ))
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin, heq.filter_mono nhdsWithin_le_nhds,
    heq.deriv.filter_mono nhdsWithin_le_nhds,
    (hg.continuousAt.eventually_ne hne).filter_mono nhdsWithin_le_nhds,
    hg.eventually_analyticAt.filter_mono nhdsWithin_le_nhds] with w hw hv hd hn ha
  have hnw : w - z ≠ 0 := sub_ne_zero.mpr hw
  have hf' : DifferentiableAt ℂ (fun t : ℂ => t-z) w := by fun_prop
  have hu : deriv (fun t : ℂ => t-z) w = 1 := ((hasDerivAt_id' w).sub_const z).deriv
  change _ = (w-z) * deriv F w / F w
  rw [hd, hv, mul_div_assoc, ← logDeriv_apply,
    logDeriv_fun_mul (f := fun t : ℂ => (t-z)^m) (g := g) w (pow_ne_zero m hnw) hn (hf'.pow m) ha.differentiableAt,
    logDeriv_fun_pow hf' m, logDeriv_apply (fun t : ℂ => t-z), hu]
  field_simp

/-- The leading complex coefficient appears in every direction as
a multiple of the same m-th power. -/
theorem angular_limit {g : ℂ → ℂ} (hg : ContinuousAt g z)
    (he : ∀ᶠ w in 𝓝 z, F w = (w-z)^m * g w) (u : ℂ) :
    Tendsto (fun t : ℂ => F (z+t*u) / t^m) (𝓝[≠] 0) (𝓝 (u^m*g z)) := by
  have ht : Tendsto (fun t : ℂ => z+t*u) (𝓝[≠] 0) (𝓝 z) := by
    have h0 : Tendsto (fun t : ℂ => t) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (h0.mul_const u).const_add z
  refine ((hg.tendsto.comp ht).const_mul (u^m)).congr' ?_
  filter_upwards [self_mem_nhdsWithin, ht.eventually he] with t ht0 htF
  change t ≠ 0 at ht0
  rw [htF, add_sub_cancel_left, mul_pow, mul_assoc, mul_div_cancel_left₀ _ (pow_ne_zero m ht0)]
  rfl

/-- Spatial shape, complex phase and radial tangent use a single factor. -/
theorem field_paint (K : Type) [Field K] [NumberField K] {s : ℂ}
    (hl : 0 < s.re) (hu : s.re < 1) (hz : mixedThetaContinuation K s = 0) :
    ∃ (m : ℕ) (R : ℝ) (a : ℂ), 0 < m ∧ 0 < R ∧ a ≠ 0 ∧
      analyticOrderAt (mixedThetaContinuation K) s = m ∧
      RoundAt (mixedThetaSignedReading K) s m R ‖a‖ ∧
      (∀ u : ℂ, Tendsto (fun t : ℂ => mixedThetaSignedReading K (s+t*u) / t^m)
        (𝓝[≠] 0) (𝓝 (u^m*a))) ∧
      Tendsto (radial (mixedThetaSignedReading K) s) (𝓝[≠] s) (𝓝 (m:ℂ)) := by
  obtain ⟨k,hk,ho,ho'⟩ := field_zero_order K hl hu hz
  have ha := reading_analytic K hl hu
  obtain ⟨g,hg,hne,he⟩ := ha.analyticOrderAt_eq_natCast.mp ho'
  simp only [smul_eq_mul] at he
  obtain ⟨r,hr,hr'⟩ := round_of_factor hk hg.continuousAt hne he
  exact ⟨k,r,g s,hk,hr,hne,ho,hr',angular_limit hg.continuousAt he, radial_limit ha ho'⟩

end FieldTarget.AreaReview
end
