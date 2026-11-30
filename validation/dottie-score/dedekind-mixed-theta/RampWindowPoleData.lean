import RampLogMellin
import DyadicWindowArea

/-! The centered ramp produces the same signed Landau test on a right half-plane.
The ramp multiplier requires the series for `-logDeriv` to retain positive
residues at possible real zeros between one half and one. -/

namespace RampPrimeWindow

open Complex Filter Set
open DyadicPrimeWindow (shiftedZeros windowPositiveArea windowHypU_of_cofinal_area)
open scoped Topology

noncomputable section

private theorem series_im_zero {f : ℕ → ℝ} {x : ℝ} {v : ℂ}
    (h : LSeriesHasSum (coefficients f) (x : ℂ) v) : v.im = 0 := by
  have hTerm (n : ℕ) : (LSeries.term (coefficients f) (x : ℂ) n).im = 0 := by
    by_cases hn : n = 0
    · simp [hn]
    · rw [LSeries.term_of_ne_zero hn, coefficients, ← Complex.ofReal_natCast,
        ← ofReal_cpow (Nat.cast_nonneg n), ← ofReal_div, ofReal_im]
  have hs := Complex.imCLM.hasSum h
  change HasSum (fun n ↦ (LSeries.term (coefficients f) (x : ℂ) n).im) v.im at hs
  simp_rw [hTerm] at hs
  exact hs.unique hasSum_zero

theorem center_eq_of_hasSum {f : ℕ → ℝ} {H : ℂ → ℂ}
    (hH : AnalyticAt ℂ H 1) (hn : H 1 ≠ 0)
    (hSeries : ∀ s : ℂ, 1 < s.re → LSeriesHasSum (coefficients f) s (-logDeriv H s)) :
    -logDeriv H 1 = ((-logDeriv H 1).re : ℂ) := by
  have hA : AnalyticAt ℂ (logDeriv H) 1 := hH.deriv.div hH hn
  have hLim : Tendsto (fun x : ℝ ↦ (-logDeriv H (x : ℂ)).im) (𝓝[>] 1)
      (𝓝 (-logDeriv H 1).im) := by
    have hIn : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝[>] 1) (𝓝 (1 : ℂ)) := by
      simpa only [ofReal_one] using
        (continuous_ofReal.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    exact continuous_im.continuousAt.tendsto.comp (hA.neg.continuousAt.tendsto.comp hIn)
  have hZero : Tendsto (fun x : ℝ ↦ (-logDeriv H (x : ℂ)).im) (𝓝[>] 1) (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (series_im_zero (hSeries (x : ℂ) (by simpa using hx))).symm
  exact Complex.ext (by simp) (by simpa using tendsto_nhds_unique hLim hZero)

private theorem analyticAt_dslope {f : ℂ → ℂ} {a s : ℂ} (hf : AnalyticAt ℂ f s) :
    AnalyticAt ℂ (dslope f a) s := by
  by_cases hsa : s = a
  · subst s
    obtain ⟨_, hp⟩ := hf
    exact ⟨_, hp.has_fpower_series_dslope_fslope⟩
  have h : AnalyticAt ℂ (fun w ↦ (f w - f a) / (w - a)) s :=
    (hf.sub analyticAt_const).div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr hsa)
  apply h.congr
  filter_upwards [isOpen_compl_singleton.mem_nhds hsa] with w hw
  rw [dslope_of_ne _ hw, slope_def_field]

private def numerator (H : ℂ → ℂ) (c : ℝ) (s : ℂ) : ℂ := -logDeriv H s - (c : ℂ) * s

/-- The divided difference includes the analytic value at one. -/
def transform (H : ℂ → ℂ) (c : ℝ) (s : ℂ) : ℂ := dslope (numerator H c) 1 s / s

theorem transform_eq {H : ℂ → ℂ} {c : ℝ} (hc : -logDeriv H 1 = (c : ℂ))
    {s : ℂ} (hs : s ≠ 1) :
    transform H c s = (-logDeriv H s - (c : ℂ) * s) / (s * (s - 1)) := by
  have hzero : numerator H c 1 = 0 := by simp [numerator, hc]
  rw [transform, dslope_of_ne _ hs, slope_def_field, hzero, sub_zero, div_div,
    mul_comm (s - 1) s, numerator]

private theorem transform_analyticAt {H : ℂ → ℂ} {s : ℂ} (hs : s ≠ 0)
    (hH : AnalyticAt ℂ H s) (hn : H s ≠ 0) (c : ℝ) : AnalyticAt ℂ (transform H c) s := by
  have hLog : AnalyticAt ℂ (logDeriv H) s := hH.deriv.div hH hn
  exact (analyticAt_dslope (hLog.neg.sub (analyticAt_const.mul analyticAt_id))).div analyticAt_id hs

private def multiplier (s : ℂ) : ℂ := - (s * (s - 1))⁻¹

private theorem multiplier_analyticAt {s : ℂ} (hs : s ≠ 0) (h₁ : s ≠ 1) :
    AnalyticAt ℂ multiplier s :=
  ((analyticAt_id.mul (analyticAt_id.sub analyticAt_const)).inv (mul_ne_zero hs (sub_ne_zero.mpr h₁))).neg

private theorem transform_principal_part {H : ℂ → ℂ} {c : ℝ} (hc : -logDeriv H 1 = (c : ℂ))
    {ρ : ℂ} (hρ : 0 < ρ.re) (hρ₁ : ρ ≠ 1) (hH : AnalyticAt ℂ H ρ)
    (hz : H ρ = 0) (hfinite : analyticOrderAt H ρ ≠ ⊤)
    (hreal : ρ.im = 0 → ρ.re < 1) :
    ∃ d : ℂ, d ≠ 0 ∧ (ρ.im = 0 → 0 < d.re ∧ d.im = 0) ∧
      ∃ R : ℂ → ℂ, AnalyticAt ℂ R ρ ∧
        ∀ᶠ s in 𝓝[≠] ρ, transform H c s = d / (s - ρ) + R s := by
  let m := analyticOrderNatAt H ρ
  have hm : m ≠ 0 := by
    intro hm₀
    apply hH.analyticOrderAt_ne_zero.mpr hz
    rw [← Nat.cast_analyticOrderNatAt hfinite, show analyticOrderNatAt H ρ = 0 from hm₀, Nat.cast_zero]
  have hρ0 : ρ ≠ 0 := by rintro rfl; norm_num at hρ
  obtain ⟨R, hR, hLoc⟩ := DyadicPrimeWindow.logDeriv_principal_part hH hfinite
  have hM := multiplier_analyticAt hρ0 hρ₁
  refine ⟨(m : ℂ) * multiplier ρ, mul_ne_zero (Nat.cast_ne_zero.mpr hm)
    (neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero hρ0 (sub_ne_zero.mpr hρ₁)))), ?_,
    fun s ↦ dslope multiplier ρ s * (m : ℂ) + multiplier s * (R s + (c : ℂ) * s),
    ((analyticAt_dslope hM).mul analyticAt_const).add
      (hM.mul (hR.add (analyticAt_const.mul analyticAt_id))), ?_⟩
  · intro hi
    have he : ρ = (ρ.re : ℂ) := Complex.ext (by simp) (by simpa using hi)
    have hcoe : multiplier ρ = ((- (ρ.re * (ρ.re - 1))⁻¹ : ℝ) : ℂ) := by
      conv_lhs => rw [he]
      push_cast
      rfl
    rw [hcoe, ← ofReal_natCast, ← ofReal_mul, ofReal_re, ofReal_im]
    exact ⟨mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)) (neg_pos.mpr
      (inv_lt_zero'.mpr (mul_neg_of_pos_of_neg hρ (sub_neg.mpr (hreal hi))))), rfl⟩
  · filter_upwards [hLoc, nhdsWithin_le_nhds (isOpen_compl_singleton.mem_nhds hρ₁),
      self_mem_nhdsWithin] with s hLog h₁ hne
    change s ≠ 1 at h₁
    change s ≠ ρ at hne
    rw [transform_eq hc h₁, hLog, dslope_of_ne _ hne, slope_def_field]
    simp only [multiplier, div_eq_mul_inv]
    ring

theorem poleData_of_hasSum {f : ℕ → ℝ} {H : ℂ → ℂ} {c B : ℝ}
    (hB : 0 < B) (hf : ∀ n, |f n| ≤ B)
    (hH : AnalyticOnNhd ℂ H {w | 1 / 2 < w.re}) (hOne : H 1 ≠ 0)
    (hAbove : ∀ s : ℂ, 1 < s.re → H s ≠ 0) (hc : -logDeriv H 1 = (c : ℂ))
    (hSeries : ∀ s : ℂ, 1 < s.re → LSeriesHasSum (coefficients f) s (-logDeriv H s)) :
    Deduction.PoleData (logCenteredRamp f c)
      (fun z ↦ transform H c (z + ((1 / 2 : ℝ) : ℂ))) (shiftedZeros H (1 / 2)) := by
  let a : ℝ := 1 / 2
  have ha : a < (1 : ℂ).re := by norm_num [a]
  have hPre : IsPreconnected {s : ℂ | a < s.re} :=
    (convex_halfSpace_gt Complex.reLm.isLinear a).isPreconnected
  have hFinite {s : ℂ} (hs : a < s.re) : analyticOrderAt H s ≠ ⊤ := by
    refine hH.analyticOrderAt_ne_top_of_isPreconnected hPre ha hs ?_
    intro hTop
    exact hOne (analyticOrderAt_eq_top.mp hTop).self_of_nhds
  have hHalf {z : ℂ} (hz : 0 < z.re) : a < (z + a).re := by simp [hz]
  have hShift (z : ℂ) : AnalyticAt ℂ (fun w : ℂ ↦ w + a) z := analyticAt_id.add analyticAt_const
  have hMap (z : ℂ) : Tendsto (fun w : ℂ ↦ w + a) (𝓝[≠] z) (𝓝[≠] (z + a)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(hShift z).continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact fun he ↦ hw (add_right_cancel he)
  refine ⟨logCenteredRamp_measurable f c, logCenteredRamp_growth hB hf c, ?_,
    fun _ hz ↦ hz.1, ?_, ?_, ?_⟩
  · intro z hz
    have hRe : 1 < (z + a).re := by simp [a]; linarith
    have hNe : z + a ≠ 1 := by rintro h; rw [h] at hRe; norm_num at hRe
    rw [transform_eq hc hNe, logCenteredRamp_laplace_of_hasSum hRe (hSeries _ hRe)]
  · intro z hz
    have hIn := hHalf hz.1
    have h0 : z + a ≠ 0 := by rintro h; rw [h] at hIn; norm_num [a] at hIn
    have hn : H (z + a) ≠ 0 := fun hzero ↦ hz.2 ⟨hz.1, hzero⟩
    exact ((transform_analyticAt h0 (hH _ hIn) hn c).comp (f := fun w : ℂ ↦ w + a)
      (x := z) (hShift z)).differentiableAt.differentiableWithinAt
  · intro z hz
    have hIn := hHalf hz
    have hIso : ∀ᶠ s in 𝓝[≠] (z + a), H s ≠ 0 :=
      (hH _ hIn).eventually_eq_zero_or_eventually_ne_zero.resolve_left
        (fun he ↦ hFinite hIn (analyticOrderAt_eq_top.mpr he))
    exact ((hMap z).eventually hIso).mono (fun _ hn hm ↦ hn hm.2)
  · intro z hz
    let ρ := z + a
    have hRe : a < ρ.re := hHalf hz.1
    have hρ₁ : ρ ≠ 1 := fun h ↦ hOne (h ▸ hz.2)
    have hReal (hi : ρ.im = 0) : ρ.re < 1 := by
      by_contra! hge
      rcases hge.eq_or_lt with he | hlt
      · exact hρ₁ (Complex.ext (by simpa using he.symm) (by simpa using hi))
      · exact hAbove ρ hlt hz.2
    obtain ⟨d, hd, hdReal, R, hR, hLoc⟩ := transform_principal_part hc (by dsimp [a] at hRe; linarith)
      hρ₁ (hH _ hRe) hz.2 (hFinite hRe) hReal
    refine ⟨d, hd, fun hi ↦ hdReal (by simpa [ρ] using hi), fun w ↦ R (w + a),
      hR.comp (f := fun w : ℂ ↦ w + a) (x := z) (hShift z), ?_⟩
    filter_upwards [(hMap z).eventually hLoc] with w hw
    rw [hw]
    simp [ρ]

/-- A positive-area budget for the centered ramp on cofinally many log windows. -/
def CofinalCenteredRampArea (f : ℕ → ℝ) (c : ℝ) : Prop :=
  ∀ κ : ℝ, 0 < κ → κ < 1 / 2 → ∃ δ > 0, ∀ U₀ : ℝ,
    ∃ U ≥ U₀, windowPositiveArea (logCenteredRamp f c) 0 δ U ≤ Real.exp (κ * U)

theorem nonzero_right_of_cofinal_ramp_areas {f : ℕ → ℝ} {H : ℂ → ℂ} {c B : ℝ}
    (hB : 0 < B) (hf : ∀ n, |f n| ≤ B)
    (hH : AnalyticOnNhd ℂ H {w | 1 / 2 < w.re}) (hOne : H 1 ≠ 0)
    (hAbove : ∀ s : ℂ, 1 < s.re → H s ≠ 0) (hc : -logDeriv H 1 = (c : ℂ))
    (hSeries : ∀ s : ℂ, 1 < s.re → LSeriesHasSum (coefficients f) s (-logDeriv H s))
    (hArea : CofinalCenteredRampArea f c) {w : ℂ} (hlo : 1 / 2 < w.re) (hhi : w.re < 1) : H w ≠ 0 := by
  let κ := (w.re - 1 / 2) / 2
  have hκ : 0 < κ := by dsimp [κ]; linarith
  have hκ' : κ < 1 / 2 := by dsimp [κ]; linarith
  obtain ⟨δ, hδ, hW⟩ := hArea κ hκ hκ'
  let z := w - ((1 / 2 : ℝ) : ℂ)
  have hzre : κ < z.re := by simp only [z, sub_re, ofReal_re, κ]; linarith
  intro hz
  have hzMem : z ∈ shiftedZeros H (1 / 2) :=
    ⟨hκ.trans hzre, by simpa only [z, sub_add_cancel] using hz⟩
  have hPole := poleData_of_hasSum hB hf hH hOne hAbove hc hSeries
  exact (not_le_of_gt hzre) (Deduction.landau_window hPole hκ (by linarith) hδ
    (windowHypU_of_cofinal_area hPole hκ.le hW) z hzMem)

#print axioms center_eq_of_hasSum
#print axioms transform_eq
#print axioms poleData_of_hasSum
#print axioms nonzero_right_of_cofinal_ramp_areas

end
end RampPrimeWindow
