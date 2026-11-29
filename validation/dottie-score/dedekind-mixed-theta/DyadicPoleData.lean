import DyadicLogMellin
import Development.AutomorphicArithmetic.DedekindLFunctions.LandauZeroFreeCriterion

/-! A half-plane adapter to the signed-window Landau criterion. -/

namespace DyadicPrimeWindow

open Complex Filter Set
open scoped Topology

noncomputable section

/-- Zeros of `H` to the right of `a`, translated to the positive half-plane. -/
def shiftedZeros (H : ℂ → ℂ) (a : ℝ) : Set ℂ :=
  {z | 0 < z.re ∧ H (z + a) = 0}

/-- The signed dyadic window supplies the existing Landau detector's pole data.
Only the right half-plane of the original variable is used. -/
theorem poleData_of_hasSum {b : ℕ → ℝ} {H Q : ℂ → ℂ} {a : ℝ} (ha : 0 ≤ a)
    (hH : AnalyticOnNhd ℂ H {s : ℂ | a < s.re})
    (hQ : AnalyticOnNhd ℂ Q {s : ℂ | a < s.re})
    (hne : ∃ s : ℂ, a < s.re ∧ H s ≠ 0)
    (hSeries : ∀ s : ℂ, 1 < s.re →
      LSeriesHasSum (fun n ↦ (b n : ℂ)) s (logDeriv H s - Q s)) :
    Deduction.PoleData (logWindow b a) (fun z ↦ correctedTransform H Q (z + a)) (shiftedZeros H a) := by
  obtain ⟨s₀, hs₀, hs₀ne⟩ := hne
  have hPre : IsPreconnected {s : ℂ | a < s.re} :=
    (convex_halfSpace_gt Complex.reLm.isLinear a).isPreconnected
  have hFinite {s : ℂ} (hs : a < s.re) : analyticOrderAt H s ≠ ⊤ := by
    refine hH.analyticOrderAt_ne_top_of_isPreconnected hPre hs₀ hs ?_
    intro hTop
    exact hs₀ne (analyticOrderAt_eq_top.mp hTop).self_of_nhds
  have hHalf {z : ℂ} (hz : 0 < z.re) : a < (z + a).re := by
    simp only [add_re, ofReal_re]
    linarith
  have hShift (z : ℂ) : AnalyticAt ℂ (fun w : ℂ ↦ w + a) z := analyticAt_id.add analyticAt_const
  refine {
    meas := logWindow_measurable b a
    growth := logWindow_growth ha (hSeries 2 (by norm_num)).LSeriesSummable
    laplace := ?_
    pos := fun _ hz ↦ hz.1
    diff := ?_
    iso := ?_
    pole := ?_ }
  · intro z hz
    have hRe : 1 < (z + a).re := by
      simp only [add_re, ofReal_re]
      linarith
    exact (logWindow_laplace_of_hasSum (zero_lt_one.trans hRe) (hSeries _ hRe)).symm
  · intro z hz
    have hIn := hHalf hz.1
    have hn : H (z + a) ≠ 0 := fun hzero ↦ hz.2 ⟨hz.1, hzero⟩
    have hA := correctedTransform_analyticAt (ha.trans_lt hIn) (hH _ hIn) hn (hQ _ hIn)
    exact (hA.comp (f := fun w : ℂ ↦ w + a) (x := z) (hShift z)).differentiableAt.differentiableWithinAt
  · intro z hz
    have hIn := hHalf hz
    have hIso : ∀ᶠ s in 𝓝[≠] (z + a), H s ≠ 0 :=
      (hH _ hIn).eventually_eq_zero_or_eventually_ne_zero.resolve_left
        (fun he ↦ hFinite hIn (analyticOrderAt_eq_top.mpr he))
    have hMap : Tendsto (fun w : ℂ ↦ w + a) (𝓝[≠] z) (𝓝[≠] (z + a)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨(hShift z).continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact fun he ↦ hw (add_right_cancel he)
    exact (hMap.eventually hIso).mono (fun _ hn hm ↦ hn hm.2)
  · intro z hz
    have hIn := hHalf hz.1
    exact ⟨_, correctedTransform_shift_principal_part (ha.trans_lt hIn)
      (hH _ hIn) hz.2 (hFinite hIn) (hQ _ hIn)⟩

#print axioms poleData_of_hasSum

end
end DyadicPrimeWindow
