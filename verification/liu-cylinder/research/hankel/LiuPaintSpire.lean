import LiuPaintParabolic
import SuperZeta.Dottie

/-! Choose an analytic weight after prescribing a return. Its first-order
data are forced, although the weight can depend on the function and center.
This also works for the original Dottie scalar return in affine coordinates. -/
noncomputable section
namespace FieldTarget.PaintBlock.Motion
open Complex Filter Topology SuperZeta.Reciprocal SuperZeta.Dottie

theorem secant_deriv {T : ℂ → ℂ} {w : ℂ} (ht : AnalyticAt ℂ T w) :
    deriv (deriv T) w = 2 * deriv (dslope T w) w := by
  let u := dslope T w
  have hu : AnalyticAt ℂ u w := ht.dslope w
  have he : T = fun z => T w + (z-w)*u z := by
    funext z
    rw [show (z-w)*u z = T z - T w by simpa [smul_eq_mul] using sub_smul_dslope T w z]
    ring
  have hd : deriv T =ᶠ[𝓝 w] fun z => u z + (z-w)*deriv u z := by
    filter_upwards [hu.eventually_analyticAt] with z h
    conv => lhs; rw [he]
    rw [((((hasDerivAt_id' z).sub_const w).fun_mul h.differentiableAt.hasDerivAt).const_add
      (T w)).deriv,one_mul]
  rw [hd.deriv_eq]
  have hh := hu.differentiableAt.hasDerivAt.fun_add
    (((hasDerivAt_id' w).sub_const w).fun_mul hu.deriv.differentiableAt.hasDerivAt)
  rw [hh.deriv,sub_self,zero_mul,one_mul,add_zero,two_mul]

/-- The weight is allowed to depend on the prescribed return T and on F.
Its tangent is fixed by the multiplicity and the second derivative of T. -/
theorem prescribe {F T : ℂ → ℂ} {w : ℂ} {m : ℕ} (hf : AnalyticAt ℂ F w)
    (ho : analyticOrderAt F w = m) (ht : AnalyticAt ℂ T w)
    (ht0 : T w = w) (ht1 : deriv T w = 1) :
    ∃ W : ℂ → ℂ, AnalyticAt ℂ W w ∧ W w = 1 ∧
      deriv W w = (m:ℂ) * deriv (deriv T) w / 2 ∧
      ∀ᶠ z in 𝓝 w, F (T z) = W z * F z := by
  obtain ⟨g,hg,hg0,hgF⟩ := hf.analyticOrderAt_eq_natCast.mp ho
  simp only [smul_eq_mul] at hgF
  let u := dslope T w
  have hu : AnalyticAt ℂ u w := ht.dslope w
  have hu0 : u w = 1 := by rw [show u = dslope T w by rfl,dslope_same,ht1]
  have hgt : AnalyticAt ℂ g (T w) := by rwa [ht0]
  have hq : AnalyticAt ℂ (fun z => g (T z) / g z) w := (hgt.comp ht).div hg hg0
  refine ⟨fun z => u z ^ m * (g (T z) / g z), (hu.pow m).mul hq,?_,?_,?_⟩
  · simp [hu0,ht0,hg0]
  · have hd := (hu.differentiableAt.hasDerivAt.fun_pow m).fun_mul
      ((hgt.differentiableAt.hasDerivAt.comp w ht.differentiableAt.hasDerivAt).div
        hg.differentiableAt.hasDerivAt hg0)
    change deriv (fun z => u z ^ m * (g ∘ T / g) z) w = _
    rw [hd.deriv,secant_deriv ht]
    simp only [Pi.div_apply,hu0,one_pow,Function.comp_apply,ht0,ht1,div_self hg0,mul_one,one_mul,
      mul_comm (g w) (deriv g w),sub_self,zero_div,add_zero]
    unfold u
    ring
  · have hT : Tendsto T (𝓝 w) (𝓝 w) := by simpa only [ht0] using ht.continuousAt.tendsto
    filter_upwards [hgF,hT.eventually hgF,hg.continuousAt.eventually_ne hg0] with z hz hz' hn
    have hs : (z-w)*u z = T z - w := by
      simpa [smul_eq_mul,ht0] using sub_smul_dslope T w z
    rw [hz',hz,← hs,mul_pow]
    field_simp

theorem scalar_second (L z : ℂ) :
    deriv (deriv (scalarReturn L)) z = -L*(1 + L*exp (-L*z)) * deriv (scalarReturn L) z := by
  have he : deriv (scalarReturn L) = fun x => -L^2 * exp (-L*x) * scalarReturn L x :=
    funext fun x => (scalar_hasDerivAt L x).deriv
  have hd := ((((hasDerivAt_id' z).const_mul (-L)).cexp).const_mul (-L^2)).fun_mul
    (scalar_hasDerivAt L z)
  rw [he,hd.deriv]
  ring

theorem dottie_regular {d : ℝ} (hd : d ∈ Set.Ioo 0 (Real.pi/2)) (he : d = Real.cos d) :
    let G := scalarReturn (parameter d)
    let a := (phasePair d).1
    G a = a ∧ deriv G a = 1 ∧ deriv (deriv G) a ≠ 0 := by
  obtain ⟨hp,h1,hY⟩ := dottie_fixed_multiplier hd he
  have hL : parameter d ≠ 0 := by
    rw [parameter,hY]; exact mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr (Real.exp_pos _).ne')
  have hlog := (centerline_lifts (show Real.cos d ≠ 0 by rw [← he]; exact hd.1.ne')).1
  have hU : 1 + upperLog d ≠ 0 := by
    intro e
    have hh := congrArg Complex.im e
    simp [upperLog] at hh
    exact hd.1.ne' hh
  refine ⟨(fixed_return_multiplier hp).1,h1,?_⟩
  have hphase : (phasePair d).2 = exp (-parameter d * (phasePair d).1) :=
    ((fixed_iff _ _ _).mp hp).2
  rw [scalar_second,h1,mul_one,← hphase,hlog]
  exact mul_ne_zero (neg_ne_zero.mpr hL) hU

def centered (G : ℂ → ℂ) (a w b z : ℂ) := w + (G (a+b*(z-w))-a)/b

theorem centered_jet {G : ℂ → ℂ} {a w b : ℂ} (hg : Differentiable ℂ G)
    (ha : G a = a) (hg1 : deriv G a = 1) (hb : b ≠ 0) :
    AnalyticAt ℂ (centered G a w b) w ∧ centered G a w b w = w ∧
    deriv (centered G a w b) w = 1 ∧
    deriv (deriv (centered G a w b)) w = deriv (deriv G) a * b := by
  let J := fun z : ℂ => a+b*(z-w)
  have hj (z : ℂ) : HasDerivAt J b z := by
    simpa [J] using ((((hasDerivAt_id' z).sub_const w).const_mul b).const_add a)
  have hj0 : J w = a := by simp [J]
  have hd (z : ℂ) : HasDerivAt (centered G a w b) (deriv G (J z)) z := by
    have hh := (((((hg (J z)).hasDerivAt.comp z (hj z)).sub_const a).div_const b).const_add w)
    rwa [mul_div_cancel_right₀ _ hb] at hh
  refine ⟨Differentiable.analyticAt (fun z => (hd z).differentiableAt) _, by simp [centered,ha],
    by rw [(hd w).deriv,hj0,hg1],?_⟩
  have hdd : deriv (centered G a w b) = deriv G ∘ J := funext fun z => (hd z).deriv
  rw [hdd,deriv_comp w (hg.deriv (J w)) (hj w).differentiableAt,hj0,(hj w).deriv]

theorem dottie_weight {d : ℝ} (hd : d ∈ Set.Ioo 0 (Real.pi/2)) (he : d = Real.cos d)
    {F : ℂ → ℂ} {w : ℂ} {m : ℕ} (hf : AnalyticAt ℂ F w)
    (hm : 0 < m) (ho : analyticOrderAt F w = m) {C : ℝ} (hc : 0 < C) :
    ∃ b : ℂ, b ≠ 0 ∧ ∃ W : ℂ → ℂ, AnalyticAt ℂ W w ∧ W w = 1 ∧
      deriv W w = 2*(C:ℂ) ∧ ∀ᶠ z in 𝓝 w,
        F (centered (scalarReturn (parameter d)) (phasePair d).1 w b z) = W z * F z := by
  let G := scalarReturn (parameter d)
  let a := (phasePair d).1
  obtain ⟨ha,hg1,hg2⟩ := dottie_regular hd he
  let b := 4 * (C:ℂ) / ((m:ℂ) * deriv (deriv G) a)
  have hm0 : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hc0 : (C:ℂ) ≠ 0 := ofReal_ne_zero.mpr hc.ne'
  have hb : b ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) hc0) (mul_ne_zero hm0 hg2)
  have hg : Differentiable ℂ G := fun z => (scalar_hasDerivAt _ z).differentiableAt
  obtain ⟨ht,ht0,ht1,ht2⟩ := centered_jet (w := w) hg ha hg1 hb
  obtain ⟨W,hW,hW0,hW1,hWe⟩ := prescribe hf ho ht ht0 ht1
  refine ⟨b,hb,W,hW,hW0,?_,hWe⟩
  rw [hW1,ht2]
  have hne : deriv (deriv G) a ≠ 0 := hg2
  unfold b a
  unfold a at hne
  field_simp
  ring

open AreaReview AreaReview.Scale

/-- One weight at the assumed zero realizes the actual two-exponential
return locally and retains the same test there for every truncation.
No common weight over a box is asserted. -/
theorem field_spire (K : Type) [Field K] [NumberField K]
    {d : ℝ} (hd : d ∈ Set.Ioo 0 (Real.pi/2)) (he : d = Real.cos d)
    {w : ℂ} (hw : w ∈ right) (hz : mixedThetaEntireReading K w = 0)
    {C : ℝ} (hc : 0 < C) :
    ∃ b : ℂ, b ≠ 0 ∧ ∃ W : ℂ → ℂ, AnalyticAt ℂ W w ∧ W w = 1 ∧
      deriv W w = 2*(C:ℂ) ∧
      (∀ᶠ z in 𝓝 w, mixedThetaEntireReading K
        (centered (scalarReturn (parameter d)) (phasePair d).1 w b z) =
          W z * mixedThetaEntireReading K z) ∧
      ∀ j : ℕ, Contracts (W * paired K j) (paired K j) w w ↔
        Contracts (tilt (paired K j) w C) (paired K j) w w := by
  obtain ⟨m,hm,ho,_⟩ := entire_order K hw hz
  obtain ⟨b,hb,W,hW,hW0,hW1,hWe⟩ :=
    dottie_weight hd he ((mixedThetaEntireReading_differentiable K).analyticAt w) hm ho hc
  exact ⟨b,hb,W,hW,hW0,hW1,hWe, fun j =>
    same_first_order ((paired_diff K j).analyticAt w) hW hW0 hW1⟩

end FieldTarget.PaintBlock.Motion
end
#print axioms FieldTarget.PaintBlock.Motion.dottie_weight
#print axioms FieldTarget.PaintBlock.Motion.field_spire
