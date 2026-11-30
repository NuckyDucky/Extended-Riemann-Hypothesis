import TwoCutoffMellin
import RampWindowPoleData

/-! The two-cutoff transform preserves the poles of the centered transform
and the positive sign of real residues in the critical strip. -/

namespace RampPrimeWindow

open Complex Filter Set
open DyadicPrimeWindow (shiftedZeros windowPositiveArea pole_forces_eventual_positive_area)
open scoped Topology
open private analyticAt_dslope from RampWindowPoleData

noncomputable section

theorem twoCutoffMultiplier_one : twoCutoffMultiplier 1 = 0 := by
  simp [twoCutoffMultiplier]

theorem twoCutoffMultiplier_analytic (s : ℂ) : AnalyticAt ℂ twoCutoffMultiplier s := by
  have h : AnalyticAt ℂ (fun w : ℂ ↦ w - 1) s := analyticAt_id.sub analyticAt_const
  exact analyticAt_const.sub (h.mul analyticAt_const).cexp'

theorem twoCutoffMultiplier_ne_zero {s : ℂ} (hs : s.re < 1) :
    twoCutoffMultiplier s ≠ 0 := by
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn : ‖exp ((s - 1) * (Real.log 2 : ℝ))‖ < 1 := by
    rw [Complex.norm_exp, Real.exp_lt_one_iff]
    simpa only [mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, sub_re, one_re] using
      mul_neg_of_neg_of_pos (sub_neg.mpr hs) hp
  intro hm
  change 1 - exp ((s - 1) * (Real.log 2 : ℝ)) = 0 at hm
  rw [(sub_eq_zero.mp hm).symm, norm_one] at hn
  exact (lt_irrefl _ hn)

theorem twoCutoffMultiplier_real_pos {s : ℂ} (hs : s.re < 1) (hi : s.im = 0) :
    0 < (twoCutoffMultiplier s).re ∧ (twoCutoffMultiplier s).im = 0 := by
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hs' : s = (s.re : ℂ) := Complex.ext (by simp) (by simpa using hi)
  have hcoe : twoCutoffMultiplier s =
      ((1 - Real.exp ((s.re - 1) * Real.log 2) : ℝ) : ℂ) := by
    conv_lhs => rw [hs']
    simp only [twoCutoffMultiplier, ofReal_sub, ofReal_one, ofReal_exp, ofReal_mul]
  rw [hcoe, ofReal_re, ofReal_im]
  exact ⟨sub_pos.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (sub_neg.mpr hs) hp)), rfl⟩

/-- The divided difference absorbs the canceled linear term at one. -/
def twoCutoffTransform (H : ℂ → ℂ) (c : ℝ) (s : ℂ) : ℂ :=
  twoCutoffMultiplier s * transform H c s + (c : ℂ) * dslope twoCutoffMultiplier 1 s

theorem twoCutoffTransform_eq {H : ℂ → ℂ} {c : ℝ} (hc : -logDeriv H 1 = (c : ℂ))
    {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) :
    twoCutoffTransform H c s =
      twoCutoffMultiplier s * (-logDeriv H s / (s * (s - 1))) := by
  rw [twoCutoffTransform, transform_eq hc h1, dslope_of_ne _ h1, slope_def_field,
    twoCutoffMultiplier_one, sub_zero]
  field_simp [h0, sub_ne_zero.mpr h1]
  ring

theorem twoCutoffPoleData_of_hasSum {f : ℕ → ℝ} {H : ℂ → ℂ} {c B : ℝ}
    (hB : 0 < B) (hf : ∀ n, |f n| ≤ B)
    (hH : AnalyticOnNhd ℂ H {s | 1 / 2 < s.re})
    (hEdge : ∀ s : ℂ, 1 ≤ s.re → H s ≠ 0) (hc : -logDeriv H 1 = (c : ℂ))
    (hSeries : ∀ s : ℂ, 1 < s.re → LSeriesHasSum (coefficients f) s (-logDeriv H s)) :
    Deduction.PoleData (logTwoCutoffRamp f)
      (fun z ↦ twoCutoffTransform H c (z + ((1 / 2 : ℝ) : ℂ))) (shiftedZeros H (1 / 2)) := by
  let a : ℂ := ((1 / 2 : ℝ) : ℂ)
  let M : ℂ → ℂ := fun z ↦ twoCutoffMultiplier (z + a)
  let Q : ℂ → ℂ := fun z ↦ (c : ℂ) * dslope twoCutoffMultiplier 1 (z + a)
  have hAbove (s : ℂ) (hs : 1 < s.re) : H s ≠ 0 := hEdge s hs.le
  have hOld := poleData_of_hasSum hB hf hH (hEdge 1 (by norm_num)) hAbove hc hSeries
  have hShift (z : ℂ) : AnalyticAt ℂ (fun w : ℂ ↦ w + a) z :=
    analyticAt_id.add analyticAt_const
  have hM (z : ℂ) : AnalyticAt ℂ M z :=
    (twoCutoffMultiplier_analytic (z + a)).comp (f := fun w : ℂ ↦ w + a) (x := z) (hShift z)
  have hQ (z : ℂ) : AnalyticAt ℂ Q z :=
    analyticAt_const.mul ((analyticAt_dslope
      (twoCutoffMultiplier_analytic (z + a))).comp (f := fun w : ℂ ↦ w + a) (x := z) (hShift z))
  refine {
    meas := logTwoCutoffRamp_measurable f
    growth := logTwoCutoffRamp_growth hB hf
    laplace := ?_
    pos := hOld.pos
    diff := ?_
    iso := hOld.iso
    pole := ?_ }
  · intro z hz
    let s := z + a
    have hs : 1 < s.re := by change 1 < (z + a).re; simp [a]; linarith
    have h0 : s ≠ 0 := by rintro h; rw [h] at hs; norm_num at hs
    have h1 : s ≠ 1 := by rintro h; rw [h] at hs; norm_num at hs
    rw [twoCutoffTransform_eq hc h0 h1, logTwoCutoffRamp_laplace_of_hasSum hs (hSeries s hs)]
  · intro z hz
    exact (((hM z).differentiableAt.differentiableWithinAt).mul (hOld.diff z hz)).add
      ((hQ z).differentiableAt.differentiableWithinAt)
  · intro z hz
    have hBefore : (z + a).re < 1 := lt_of_not_ge fun h ↦ hEdge _ h hz.2
    obtain ⟨d, hd, hdReal, R, hR, hLocal⟩ := hOld.pole z hz
    refine ⟨M z * d, mul_ne_zero (twoCutoffMultiplier_ne_zero hBefore) hd, ?_,
      fun w ↦ dslope M z w * d + M w * R w + Q w,
      (((analyticAt_dslope (hM z)).mul analyticAt_const).add ((hM z).mul hR)).add (hQ z), ?_⟩
    · intro hi
      have hsi : (z + a).im = 0 := by simpa [a] using hi
      have hMReal : 0 < (M z).re ∧ (M z).im = 0 :=
        twoCutoffMultiplier_real_pos hBefore hsi
      obtain ⟨hRe, hIm⟩ := hdReal hi
      rw [mul_re, mul_im, hMReal.2, hIm]
      simp only [mul_zero, zero_mul, sub_zero, add_zero]
      exact ⟨mul_pos hMReal.1 hRe, True.intro⟩
    · filter_upwards [hLocal, self_mem_nhdsWithin] with v hv hne
      change v ≠ z at hne
      change M v * transform H c (v + a) + Q v = _
      rw [hv, dslope_of_ne _ hne, slope_def_field]
      simp only [div_eq_mul_inv]
      ring

def CofinalTwoCutoffRampArea (f : ℕ → ℝ) : Prop :=
  ∀ κ : ℝ, 0 < κ → κ < 1 / 2 → ∃ δ > 0, ∀ U₀ : ℝ,
    ∃ U ≥ U₀, windowPositiveArea (logTwoCutoffRamp f) 0 δ U ≤ Real.exp (κ * U)

theorem nonzero_right_of_cofinal_two_cutoff_areas {f : ℕ → ℝ} {H : ℂ → ℂ} {c B : ℝ}
    (hB : 0 < B) (hf : ∀ n, |f n| ≤ B)
    (hH : AnalyticOnNhd ℂ H {s | 1 / 2 < s.re})
    (hEdge : ∀ s : ℂ, 1 ≤ s.re → H s ≠ 0) (hc : -logDeriv H 1 = (c : ℂ))
    (hSeries : ∀ s : ℂ, 1 < s.re → LSeriesHasSum (coefficients f) s (-logDeriv H s))
    (hArea : CofinalTwoCutoffRampArea f) {w : ℂ} (hlo : 1 / 2 < w.re) (hhi : w.re < 1) :
    H w ≠ 0 := by
  let κ := (w.re - 1 / 2) / 2
  have hκ : 0 < κ := by dsimp [κ]; linarith
  have hκ' : κ < 1 / 2 := by dsimp [κ]; linarith
  obtain ⟨δ, hδ, hW⟩ := hArea κ hκ hκ'
  let z := w - ((1 / 2 : ℝ) : ℂ)
  have hzre : κ < z.re := by simp only [z, sub_re, ofReal_re, κ]; linarith
  intro hz
  have hzMem : z ∈ shiftedZeros H (1 / 2) :=
    ⟨hκ.trans hzre, by simpa only [z, sub_add_cancel] using hz⟩
  have hPole := twoCutoffPoleData_of_hasSum hB hf hH hEdge hc hSeries
  obtain ⟨U₀, hAll⟩ :=
    pole_forces_eventual_positive_area hPole hκ (by linarith) hδ hzMem hzre
  obtain ⟨U, hU, hbound⟩ := hW U₀
  exact (not_le_of_gt (hAll U hU)) hbound

#print axioms twoCutoffMultiplier_ne_zero
#print axioms twoCutoffMultiplier_real_pos
#print axioms twoCutoffTransform_eq
#print axioms twoCutoffPoleData_of_hasSum
#print axioms nonzero_right_of_cofinal_two_cutoff_areas

end
end RampPrimeWindow
