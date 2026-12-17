import LiuPaintTransfer

/-! At a zero, use the root chart of its actual multiplicity. In the anchored
value transport the derivative is one. The quadratic coefficient reads the
multiplicity. This local calculation applies to any analytic function. -/
noncomputable section
namespace FieldTarget.PaintBlock.Motion
open Complex Filter Topology AreaReview AreaReview.Scale

theorem root_chart {F : ℂ → ℂ} {w : ℂ} {m : ℕ}
    (hf : AnalyticAt ℂ F w) (hm : 0 < m) (ho : analyticOrderAt F w = m) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f w ∧ f w = 0 ∧ deriv f w ≠ 0 ∧
      ∀ᶠ z in 𝓝 w, F z = (f z)^m := by
  obtain ⟨g,hg,hg0,hgF⟩ := hf.analyticOrderAt_eq_natCast.mp ho
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (g w) hm
  have ha0 : a ≠ 0 := by
    intro he
    rw [he,zero_pow hm.ne'] at ha
    exact hg0 ha.symm
  have hp : AnalyticAt ℂ (fun z : ℂ => z^m) a := by fun_prop
  have hpd : deriv (fun z : ℂ => z^m) a ≠ 0 := by
    rw [((hasDerivAt_id' a).fun_pow m).deriv]
    have hm0 : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    exact mul_ne_zero (mul_ne_zero hm0 (pow_ne_zero _ ha0)) one_ne_zero
  obtain ⟨u,hu,hu0,hup⟩ := transport_exists hg hp ha.symm hpd
  refine ⟨fun z => (z-w)*u z,AnalyticAt.mul (by fun_prop) hu, by simp,?_,?_⟩
  · rw [(((hasDerivAt_id' w).sub_const w).fun_mul hu.differentiableAt.hasDerivAt).deriv]
    simpa [hu0] using ha0
  · filter_upwards [hgF,hup] with z hz h
    rw [hz,smul_eq_mul,mul_pow,h]

theorem second_turn {f T : ℂ → ℂ} {w : ℂ} {k : ℂ}
    (hf : AnalyticAt ℂ f w) (hz : f w = 0) (hne : deriv f w ≠ 0)
    (ht : AnalyticAt ℂ T w) (ht0 : T w = w)
    (he : ∀ᶠ z in 𝓝 w, f (T z) = exp (k * (z-w)) * f z) :
    deriv T w = 1 ∧ deriv (deriv T) w = 2*k := by
  have hT : Tendsto T (𝓝 w) (𝓝 w) := by simpa only [ht0] using ht.continuousAt.tendsto
  have hder : (fun z => deriv f (T z) * deriv T z) =ᶠ[𝓝 w]
      (fun z => exp (k * (z-w)) * (deriv f z + k*f z)) := by
    have hd : f ∘ T =ᶠ[𝓝 w] (fun z => exp (k * (z-w)) * f z) := he
    filter_upwards [hd.deriv, hf.eventually_analyticAt, hT.eventually hf.eventually_analyticAt,
        ht.eventually_analyticAt] with z h h1 h2 h3
    have hd' := (((hasDerivAt_id' z).sub_const w).const_mul k).cexp.fun_mul
      h1.differentiableAt.hasDerivAt
    change deriv (f ∘ T) z = deriv (fun a => exp (k * (a-w)) * f a) z at h
    rw [deriv_comp z h2.differentiableAt h3.differentiableAt,hd'.deriv] at h
    rw [h]
    ring
  have h1 : deriv T w = 1 := by
    have hi := hder.eq_of_nhds
    simp only [ht0,hz,sub_self,mul_zero,exp_zero,one_mul,add_zero] at hi
    exact mul_left_cancel₀ hne (hi.trans (mul_one _).symm)
  refine ⟨h1,?_⟩
  have h2 := hder.deriv.eq_of_nhds
  have hL := (hf.deriv.differentiableAt.hasDerivAt.comp_of_eq w ht.differentiableAt.hasDerivAt ht0.symm).fun_mul
    ht.deriv.differentiableAt.hasDerivAt
  have hR := (((hasDerivAt_id' w).sub_const w).const_mul k).cexp.fun_mul
    (hf.deriv.differentiableAt.hasDerivAt.fun_add (hf.differentiableAt.hasDerivAt.const_mul k))
  have e := hL.deriv.symm.trans (h2.trans hR.deriv)
  simp only [Function.comp_apply, ht0,h1,hz,sub_self,mul_zero,exp_zero,one_mul,
    mul_one,add_zero] at e
  apply mul_left_cancel₀ hne
  linear_combination e

theorem anchored_turn {F : ℂ → ℂ} {w : ℂ} {m : ℕ}
    (hf : AnalyticAt ℂ F w) (hm : 0 < m) (ho : analyticOrderAt F w = m) (C : ℝ) :
    ∃ T : ℂ → ℂ, AnalyticAt ℂ T w ∧ T w = w ∧
      (∀ᶠ z in 𝓝 w, F (T z) = tilt F w C z) ∧
      deriv T w = 1 ∧ deriv (deriv T) w = 4*(C:ℂ)/m := by
  obtain ⟨f,hf',hz,hne,hpow⟩ := root_chart hf hm ho
  let k := 2*(C:ℂ)/(m:ℂ)
  let H := fun z => exp (k * (z-w)) * f z
  have hh : AnalyticAt ℂ H w := AnalyticAt.mul (by fun_prop) hf'
  obtain ⟨T,ht,ht0,he⟩ := transport_exists hh hf' (by simp [H]) hne
  obtain ⟨ht1,ht2⟩ := second_turn (k := k) hf' hz hne ht ht0 he
  refine ⟨T,ht,ht0,?_,ht1,by rw [ht2]; unfold k; ring⟩
  have hT : Tendsto T (𝓝 w) (𝓝 w) := by simpa only [ht0] using ht.continuousAt.tendsto
  have hm0 : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  filter_upwards [hpow,hT.eventually hpow,he] with z hz hz' h
  rw [hz', h, tilt, hz]
  unfold H
  rw [mul_pow, ← Complex.exp_natCast_mul, show (m:ℂ) * (k * (z-w)) =
    2 * (C:ℂ) * (z-w) by unfold k; field_simp]

theorem field_turn (K : Type) [Field K] [NumberField K] {w : ℂ} (hw : w ∈ right)
    (hz : mixedThetaEntireReading K w = 0) (C : ℝ) :
    ∃ (m : ℕ) (T : ℂ → ℂ), 0 < m ∧ analyticOrderAt (mixedThetaContinuation K) w = m ∧
      AnalyticAt ℂ T w ∧ T w = w ∧
      (∀ᶠ z in 𝓝 w, mixedThetaEntireReading K (T z) = tilt (mixedThetaEntireReading K) w C z) ∧
      deriv T w = 1 ∧ deriv (deriv T) w = 4*(C:ℂ)/m := by
  obtain ⟨m,hm,ho,ho'⟩ := entire_order K hw hz
  obtain ⟨T,ht⟩ := anchored_turn ((mixedThetaEntireReading_differentiable K).analyticAt w) hm ho C
  exact ⟨m,T,hm,ho',ht⟩

end FieldTarget.PaintBlock.Motion
end
#print axioms FieldTarget.PaintBlock.Motion.field_turn
