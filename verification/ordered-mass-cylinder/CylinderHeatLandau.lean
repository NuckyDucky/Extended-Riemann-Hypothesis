import CylinderSmoothingBound
import DyadicWindowArea

/-! Connect the normalized infinite heat series to the existing, pinned
Landau receiver. The coefficient series and cofinal area budget remain
explicit hypotheses; no numerical report supplies either hypothesis. -/

namespace CylinderHeatLandau

open Complex Filter Set MeasureTheory
open scoped Topology
open CylinderSmoothing
noncomputable section

def heatTransform (b : ℕ → ℝ) (H Q : ℂ → ℂ) (s : ℂ) : ℂ :=
  Complex.Gamma s * (1-(2:ℂ)^(-s)) * (logDeriv H s - Q s) -
    heatCutoffCorrection (fun n => (b n:ℂ)) s

theorem heatTransform_analyticAt {b : ℕ → ℝ} {H Q : ℂ → ℂ} {B : ℝ} {s : ℂ}
    (hB : 0 ≤ B) (hb : ∀ n, ‖(b n:ℂ)‖ ≤ B*(n:ℝ))
    (hs : 0 < s.re) (hH : AnalyticAt ℂ H s) (hn : H s ≠ 0)
    (hQ : AnalyticAt ℂ Q s) : AnalyticAt ℂ (heatTransform b H Q) s :=
  ((heat_multiplier_analyticAt hs).mul ((hH.deriv.div hH hn).sub hQ)).sub
    (heat_cutoff_analyticAt hB hb s)

theorem heatTransform_principal_part {b : ℕ → ℝ} {H Q : ℂ → ℂ} {B : ℝ} {ρ : ℂ}
    (hB : 0 ≤ B) (hb : ∀ n, ‖(b n:ℂ)‖ ≤ B*(n:ℝ))
    (hρ : 0 < ρ.re) (hH : AnalyticAt ℂ H ρ) (hzero : H ρ = 0)
    (hfinite : analyticOrderAt H ρ ≠ ⊤) (hQ : AnalyticAt ℂ Q ρ) :
    ∃ c : ℂ, c ≠ 0 ∧ (ρ.im = 0 → 0 < c.re ∧ c.im = 0) ∧
      ∃ W : ℂ → ℂ, AnalyticAt ℂ W ρ ∧
        ∀ᶠ s in 𝓝[≠] ρ, heatTransform b H Q s = c/(s-ρ)+W s := by
  let m := analyticOrderNatAt H ρ
  have hOrder : analyticOrderAt H ρ ≠ 0 := hH.analyticOrderAt_ne_zero.mpr hzero
  have hm : m ≠ 0 := by
    intro hm₀
    apply hOrder
    rw [← Nat.cast_analyticOrderNatAt hfinite,
      show analyticOrderNatAt H ρ = 0 from hm₀,Nat.cast_zero]
  obtain ⟨R,hR,hLoc⟩ := DyadicPrimeWindow.logDeriv_principal_part hH hfinite
  have hLoc' : ∀ᶠ s in 𝓝[≠] ρ, logDeriv H s - Q s = (m:ℂ)/(s-ρ)+(R s-Q s) := by
    filter_upwards [hLoc] with s hs
    rw [hs]
    ring
  obtain ⟨hc,hReal,W,hW,hEq⟩ := heat_preserves_principal_part hρ
    (Nat.pos_of_ne_zero hm) (hR.sub hQ) (heat_cutoff_analyticAt hB hb ρ) hLoc'
  exact ⟨_,hc,hReal,W,hW,hEq⟩

/-- Actual pole data for the complete heat reading, using the unchanged
historical Landau interface and the full logarithmic derivative series. -/
theorem heat_poleData_of_hasSum {b : ℕ → ℝ} {H Q : ℂ → ℂ} {B : ℝ}
    (hB : 0 ≤ B) (hb : ∀ n, ‖(b n:ℂ)‖ ≤ B*(n:ℝ))
    (hH : AnalyticOnNhd ℂ H {s : ℂ | (1/2:ℝ) < s.re})
    (hQ : AnalyticOnNhd ℂ Q {s : ℂ | (1/2:ℝ) < s.re})
    (hne : ∃ s : ℂ, (1/2:ℝ) < s.re ∧ H s ≠ 0)
    (hSeries : ∀ s : ℂ, 1 < s.re →
      LSeriesHasSum (fun n => (b n:ℂ)) s (logDeriv H s - Q s)) :
    Deduction.PoleData (logHeat b)
      (fun z => heatTransform b H Q (z+((1/2:ℝ):ℂ)))
      (DyadicPrimeWindow.shiftedZeros H (1/2)) := by
  let a : ℝ := 1/2
  have ha : 0 ≤ a := by norm_num [a]
  have haC : (a:ℂ) = (1/2:ℂ) := by norm_num [a]
  obtain ⟨s₀,hs₀,hs₀ne⟩ := hne
  have hPre : IsPreconnected {s : ℂ | a < s.re} :=
    (convex_halfSpace_gt Complex.reLm.isLinear a).isPreconnected
  have hFinite {s : ℂ} (hs : a < s.re) : analyticOrderAt H s ≠ ⊤ := by
    refine hH.analyticOrderAt_ne_top_of_isPreconnected hPre hs₀ hs ?_
    intro hTop
    exact hs₀ne (analyticOrderAt_eq_top.mp hTop).self_of_nhds
  have hHalf {z : ℂ} (hz : 0 < z.re) : a < (z+a).re := by
    simp only [add_re,ofReal_re]
    linarith
  have hShift (z : ℂ) : AnalyticAt ℂ (fun w : ℂ => w+a) z :=
    analyticAt_id.add analyticAt_const
  have hMap (z : ℂ) : Tendsto (fun w : ℂ => w+a) (𝓝[≠] z) (𝓝[≠] (z+a)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(hShift z).continuousAt.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact fun he => hw (add_right_cancel he)
  change Deduction.PoleData (logHeat b) (fun z => heatTransform b H Q (z+a))
    (DyadicPrimeWindow.shiftedZeros H a)
  refine {
    meas := log_heat_measurable b
    growth := log_heat_growth hB hb (hSeries 2 (by norm_num)).LSeriesSummable
    laplace := ?_
    pos := fun _ hz => hz.1
    diff := ?_
    iso := ?_
    pole := ?_ }
  · intro z hz
    have hRe : 1 < (z+a).re := by
      simp only [add_re,ofReal_re]
      linarith
    have hL := log_heat_laplace_of_hasSum (b := b) (z := z)
      (F := logDeriv H (z+a)-Q (z+a))
      (by rw [← haC]; exact zero_lt_one.trans hRe)
      (by rw [← haC]; exact hSeries _ hRe)
    simpa only [heatTransform,haC] using hL.symm
  · intro z hz
    have hIn := hHalf hz.1
    have hn : H (z+a) ≠ 0 := fun hz₀ => hz.2 ⟨hz.1,hz₀⟩
    exact ((heatTransform_analyticAt hB hb (ha.trans_lt hIn)
      (hH _ hIn) hn (hQ _ hIn)).comp
      (f := fun w : ℂ => w+a) (x := z) (hShift z)).differentiableAt.differentiableWithinAt
  · intro z hz
    have hIn := hHalf hz
    have hIso : ∀ᶠ s in 𝓝[≠] (z+a), H s ≠ 0 :=
      (hH _ hIn).eventually_eq_zero_or_eventually_ne_zero.resolve_left
        (fun he => hFinite hIn (analyticOrderAt_eq_top.mpr he))
    exact ((hMap z).eventually hIso).mono (fun _ hn hm => hn hm.2)
  · intro z hz
    have hIn := hHalf hz.1
    obtain ⟨c,hc,hReal,R,hR,hEq⟩ := heatTransform_principal_part hB hb
      (ha.trans_lt hIn) (hH _ hIn) hz.2 (hFinite hIn) (hQ _ hIn)
    refine ⟨c,hc,fun hi => hReal (by simpa using hi),fun w => R (w+a),
      hR.comp (f := fun w : ℂ => w+a) (x := z) (hShift z),?_⟩
    filter_upwards [(hMap z).eventually hEq] with w hw
    rw [hw,add_sub_add_right_eq_sub]

/-- A fixed relative-width cofinal bound for the normalized heat area
feeds the existing Landau theorem without any sharp/smooth reversal. -/
theorem nonzero_right_of_cofinal_heat_area {b : ℕ → ℝ} {H Q : ℂ → ℂ} {B : ℝ}
    (hB : 0 ≤ B) (hb : ∀ n, ‖(b n:ℂ)‖ ≤ B*(n:ℝ))
    (hH : AnalyticOnNhd ℂ H {s : ℂ | (1/2:ℝ) < s.re})
    (hQ : AnalyticOnNhd ℂ Q {s : ℂ | (1/2:ℝ) < s.re})
    (hne : ∃ s : ℂ, (1/2:ℝ) < s.re ∧ H s ≠ 0)
    (hSeries : ∀ s : ℂ, 1 < s.re →
      LSeriesHasSum (fun n => (b n:ℂ)) s (logDeriv H s - Q s))
    (hArea : ∀ κ : ℝ, 0 < κ → κ < 1/2 → ∃ δ > 0, ∀ U₀ : ℝ,
      ∃ U ≥ U₀, DyadicPrimeWindow.windowPositiveArea (logHeat b) 0 δ U ≤
        Real.exp (κ*U))
    {w : ℂ} (hlo : 1/2 < w.re) (hhi : w.re < 1) : H w ≠ 0 := by
  let κ := (w.re-1/2)/2
  have hκ : 0 < κ := by dsimp [κ]; linarith
  have hκ' : κ < 1/2 := by dsimp [κ]; linarith
  obtain ⟨δ,hδ,hW⟩ := hArea κ hκ hκ'
  let z := w-((1/2:ℝ):ℂ)
  have hzre : κ < z.re := by simp only [z,sub_re,ofReal_re,κ]; linarith
  intro hz
  have hzMem : z ∈ DyadicPrimeWindow.shiftedZeros H (1/2) :=
    ⟨hκ.trans hzre,by simpa only [z,sub_add_cancel] using hz⟩
  have hPole := heat_poleData_of_hasSum hB hb hH hQ hne hSeries
  exact (not_le_of_gt hzre) (Deduction.landau_window hPole hκ (by linarith) hδ
    (DyadicPrimeWindow.windowHypU_of_cofinal_area hPole hκ.le hW) z hzMem)

end
end CylinderHeatLandau

#print axioms CylinderHeatLandau.heatTransform_analyticAt
#print axioms CylinderHeatLandau.heatTransform_principal_part
#print axioms CylinderHeatLandau.heat_poleData_of_hasSum
#print axioms CylinderHeatLandau.nonzero_right_of_cofinal_heat_area
