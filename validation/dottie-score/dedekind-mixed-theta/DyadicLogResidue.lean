import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Local pole data for a dyadic logarithmic derivative with a holomorphic correction. -/

namespace DyadicPrimeWindow

open Complex Filter Set
open scoped Topology

noncomputable section

/-- Mellin multiplier for the window `x / 2 ≤ n < x`. -/
def multiplier (s : ℂ) : ℂ := (1 - (2 : ℂ) ^ (-s)) / s

theorem multiplier_analyticAt {s : ℂ} (hs : 0 < s.re) : AnalyticAt ℂ multiplier s := by
  have hpow : Differentiable ℂ (fun z : ℂ ↦ (2 : ℂ) ^ (-z)) :=
    differentiable_neg.const_cpow (Or.inl (by norm_num))
  exact (analyticAt_const.sub (hpow.analyticAt s)).div analyticAt_id (ne_zero_of_re_pos hs)

theorem multiplier_ne_zero {s : ℂ} (hs : 0 < s.re) : multiplier s ≠ 0 := by
  refine div_ne_zero ?_ (ne_zero_of_re_pos hs)
  have hnorm : ‖(2 : ℂ) ^ (-s)‖ < 1 := by
    change ‖((2 : ℝ) : ℂ) ^ (-s)‖ < 1
    rw [norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 2), neg_re]
    simpa only [Real.rpow_zero] using
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (neg_lt_zero.mpr hs)
  intro heq
  rw [← sub_eq_zero.mp heq, norm_one] at hnorm
  exact (lt_irrefl _) hnorm

theorem multiplier_positive_real {s : ℂ} (hs : 0 < s.re) (him : s.im = 0) :
    0 < (multiplier s).re ∧ (multiplier s).im = 0 := by
  have hReal : (s.re : ℂ) = s := Complex.ext (by simp) (by simpa using him.symm)
  have hpow : (2 : ℝ) ^ (-s.re) < 1 := by
    simpa only [Real.rpow_zero] using
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (neg_lt_zero.mpr hs)
  have he : (((1 - (2 : ℝ) ^ (-s.re)) / s.re : ℝ) : ℂ) = multiplier s := by
    simp only [multiplier, ofReal_div, ofReal_sub, ofReal_one,
      ofReal_cpow (by norm_num : 0 ≤ (2 : ℝ)), ofReal_ofNat, ofReal_neg, hReal]
  rw [← he, ofReal_re, ofReal_im]
  exact ⟨div_pos (sub_pos.mpr hpow) hs, rfl⟩

/-- A nonzero analytic germ has logarithmic derivative with residue equal to its order. -/
theorem logDeriv_principal_part {H : ℂ → ℂ} {ρ : ℂ}
    (hH : AnalyticAt ℂ H ρ) (hfinite : analyticOrderAt H ρ ≠ ⊤) :
    ∃ R : ℂ → ℂ, AnalyticAt ℂ R ρ ∧
      ∀ᶠ s in 𝓝[≠] ρ, logDeriv H s = (analyticOrderNatAt H ρ : ℂ) / (s - ρ) + R s := by
  let m := analyticOrderNatAt H ρ
  obtain ⟨G, hG, hG₀, hEq⟩ := hH.analyticOrderAt_ne_top.mp hfinite
  have hprod : H =ᶠ[𝓝[≠] ρ] (fun s ↦ (s - ρ) ^ m) * G := by
    filter_upwards [nhdsWithin_le_nhds hEq] with s hs
    simpa only [Pi.mul_apply, smul_eq_mul] using hs
  refine ⟨logDeriv G, hG.deriv.div hG hG₀, ?_⟩
  have hGa : ∀ᶠ s in 𝓝[≠] ρ, AnalyticAt ℂ G s :=
    nhdsWithin_le_nhds hG.eventually_analyticAt
  have hGn : ∀ᶠ s in 𝓝[≠] ρ, G s ≠ 0 :=
    nhdsWithin_le_nhds (hG.continuousAt.eventually_ne hG₀)
  filter_upwards [logDeriv_congr_nhdsNE hprod, hGa, hGn, self_mem_nhdsWithin] with s he ha hn hs
  have hsρ : s - ρ ≠ 0 := sub_ne_zero.mpr hs
  have hd : DifferentiableAt ℂ (fun z : ℂ ↦ (z - ρ) ^ m) s :=
    (differentiableAt_id.sub_const ρ).pow m
  have hLogPow : logDeriv (fun z : ℂ ↦ (z - ρ) ^ m) s = (m : ℂ) / (s - ρ) := by
    change logDeriv ((fun z : ℂ ↦ z ^ m) ∘ (fun z : ℂ ↦ z - ρ)) s = _
    have hp : DifferentiableAt ℂ (fun z : ℂ ↦ z ^ m) (s - ρ) := differentiableAt_id.pow m
    have hsub : DifferentiableAt ℂ (fun z : ℂ ↦ z - ρ) s := differentiableAt_id.sub_const ρ
    rw [logDeriv_comp (f := fun z : ℂ ↦ z ^ m) (g := fun z : ℂ ↦ z - ρ) (x := s) hp hsub,
      logDeriv_pow, ((hasDerivAt_id' s).sub_const ρ).deriv, mul_one]
  have hPowNe : (fun z : ℂ ↦ (z - ρ) ^ m) s ≠ 0 := pow_ne_zero m hsρ
  rw [he, logDeriv_mul (f := fun z ↦ (z - ρ) ^ m) (g := G) s hPowNe hn hd ha.differentiableAt,
    hLogPow]

/-- A holomorphic term `Q` can remove higher prime powers from the series. -/
def correctedTransform (H Q : ℂ → ℂ) (s : ℂ) : ℂ :=
  multiplier s * (logDeriv H s - Q s)

theorem correctedTransform_analyticAt {H Q : ℂ → ℂ} {s : ℂ} (hs : 0 < s.re)
    (hH : AnalyticAt ℂ H s) (hn : H s ≠ 0) (hQ : AnalyticAt ℂ Q s) :
    AnalyticAt ℂ (correctedTransform H Q) s :=
  multiplier_analyticAt hs |>.mul ((hH.deriv.div hH hn).sub hQ)

/-- The corrected transform has a simple pole with nonzero residue at each
positive-real-part zero of finite order. The residue is positive at real zeros. -/
theorem correctedTransform_principal_part {H Q : ℂ → ℂ} {ρ : ℂ} (hρ : 0 < ρ.re)
    (hH : AnalyticAt ℂ H ρ) (hzero : H ρ = 0) (hfinite : analyticOrderAt H ρ ≠ ⊤)
    (hQ : AnalyticAt ℂ Q ρ) :
    let c : ℂ := (analyticOrderNatAt H ρ : ℂ) * multiplier ρ
    c ≠ 0 ∧ (ρ.im = 0 → 0 < c.re ∧ c.im = 0) ∧
      ∃ R : ℂ → ℂ, AnalyticAt ℂ R ρ ∧
        ∀ᶠ s in 𝓝[≠] ρ, correctedTransform H Q s = c / (s - ρ) + R s := by
  let m := analyticOrderNatAt H ρ
  have hOrder : analyticOrderAt H ρ ≠ 0 := hH.analyticOrderAt_ne_zero.mpr hzero
  have hm : m ≠ 0 := by
    intro hm₀
    apply hOrder
    rw [← Nat.cast_analyticOrderNatAt hfinite, show analyticOrderNatAt H ρ = 0 from hm₀, Nat.cast_zero]
  obtain ⟨R, hR, hloc⟩ := logDeriv_principal_part hH hfinite
  have hM := multiplier_analyticAt hρ
  have hD : AnalyticAt ℂ (dslope multiplier ρ) ρ := by
    obtain ⟨_, hp⟩ := hM
    exact ⟨_, hp.has_fpower_series_dslope_fslope⟩
  refine ⟨mul_ne_zero (Nat.cast_ne_zero.mpr hm) (multiplier_ne_zero hρ), ?_,
    fun s ↦ dslope multiplier ρ s * (m : ℂ) + multiplier s * (R s - Q s),
    (hD.mul analyticAt_const).add (hM.mul (hR.sub hQ)), ?_⟩
  · intro hi
    obtain ⟨hRe, hIm⟩ := multiplier_positive_real hρ hi
    simp only [mul_re, mul_im, natCast_re, natCast_im, hIm, mul_zero, zero_mul, sub_zero, add_zero]
    exact ⟨mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)) hRe, True.intro⟩
  · filter_upwards [hloc, self_mem_nhdsWithin] with s hs hne
    change s ≠ ρ at hne
    rw [correctedTransform, hs, dslope_of_ne _ hne, slope_def_field]
    ring

/-- Translating the spectral variable by a real constant preserves the residue. -/
theorem correctedTransform_shift_principal_part {H Q : ℂ → ℂ} {z : ℂ} {a : ℝ}
    (hRe : 0 < (z + a).re) (hH : AnalyticAt ℂ H (z + a)) (hzero : H (z + a) = 0)
    (hfinite : analyticOrderAt H (z + a) ≠ ⊤) (hQ : AnalyticAt ℂ Q (z + a)) :
    let c : ℂ := (analyticOrderNatAt H (z + a) : ℂ) * multiplier (z + a)
    c ≠ 0 ∧ (z.im = 0 → 0 < c.re ∧ c.im = 0) ∧
      ∃ R : ℂ → ℂ, AnalyticAt ℂ R z ∧
        ∀ᶠ w in 𝓝[≠] z, correctedTransform H Q (w + a) = c / (w - z) + R w := by
  obtain ⟨hc, hReal, R, hR, hEq⟩ := correctedTransform_principal_part hRe hH hzero hfinite hQ
  have hShift : AnalyticAt ℂ (fun w : ℂ ↦ w + a) z := analyticAt_id.add analyticAt_const
  have hMap : Tendsto (fun w : ℂ ↦ w + a) (𝓝[≠] z) (𝓝[≠] (z + a)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hShift.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact fun he ↦ hw (add_right_cancel he)
  refine ⟨hc, fun hIm ↦ hReal (by simpa using hIm), fun w ↦ R (w + a),
    hR.comp (f := fun w : ℂ ↦ w + a) (x := z) hShift, ?_⟩
  filter_upwards [hMap.eventually hEq] with w hw
  rw [hw, add_sub_add_right_eq_sub]

#print axioms multiplier_ne_zero
#print axioms logDeriv_principal_part
#print axioms correctedTransform_analyticAt
#print axioms correctedTransform_principal_part
#print axioms correctedTransform_shift_principal_part

end
end DyadicPrimeWindow
