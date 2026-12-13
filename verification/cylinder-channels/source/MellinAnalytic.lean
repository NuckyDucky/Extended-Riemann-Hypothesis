import MellinDefs

namespace CylinderBand.Mellin

open MeasureTheory Set Filter Metric Complex
open scoped Topology ComplexConjugate

noncomputable section

def vertical (a : ℝ) : Set ℂ := {z | a < z.re ∧ z.re < 3}

theorem isOpen_vertical (a : ℝ) : IsOpen (vertical a) :=
  isOpen_Ioo.preimage Complex.continuous_re

theorem strip_eq (a : ℝ) : strip a =
    (Complex.reCLM ⁻¹' Ioo a 3) ∩ (Complex.imCLM ⁻¹' Ioo (-1) 1) := by
  ext z
  simp only [strip, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Ioo,
    Complex.reCLM_apply, Complex.imCLM_apply]
  rw [abs_lt]
  tauto

theorem isOpen_strip (a : ℝ) : IsOpen (strip a) := by
  rw [strip_eq]
  exact (isOpen_Ioo.preimage Complex.reCLM.continuous).inter
    (isOpen_Ioo.preimage Complex.imCLM.continuous)

theorem convex_strip (a : ℝ) : Convex ℝ (strip a) := by
  rw [strip_eq]
  exact ((convex_Ioo _ _).linear_preimage Complex.reCLM.toLinearMap).inter
    ((convex_Ioo _ _).linear_preimage Complex.imCLM.toLinearMap)

theorem line_arg_mem_vertical {a : ℝ} {z : ℂ} (hz : z ∈ strip a) (t : ℝ) :
    z + ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I ∈ vertical a := by
  have hr : (z + ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I).re = z.re := by simp
  exact ⟨hr ▸ hz.1, hr ▸ hz.2.1⟩

theorem continuous_line {a : ℝ} {H : ℂ → ℂ} (hH : ContinuousOn H (vertical a))
    {z : ℂ} (hz : z ∈ strip a) : Continuous (line H z) := by
  unfold line
  apply hH.comp_continuous
  · fun_prop
  · intro t
    exact line_arg_mem_vertical hz t

theorem line_hasDerivAt {a : ℝ} {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G (vertical a))
    {z : ℂ} (hz : z ∈ strip a) (t : ℝ) :
    HasDerivAt (fun w => line G w t) (line (deriv G) z t) z := by
  have h := (hG _ (line_arg_mem_vertical hz t)).differentiableAt
    ((isOpen_vertical a).mem_nhds (line_arg_mem_vertical hz t))
  have he : HasDerivAt (fun w : ℂ => w + ((2*Real.pi*t : ℝ) : ℂ) * Complex.I) 1 z :=
    (hasDerivAt_id z).add_const _
  simpa only [line, Function.comp_def, mul_one] using h.hasDerivAt.comp z he

theorem line_memLp {a : ℝ} {G : ℂ → ℂ} {B : ℝ → ℝ} (hG : ContinuousOn G (vertical a))
    (hB : MemLp B 2 volume) {z : ℂ} (hz : z ∈ strip a)
    (hbound : ∀ t : ℝ, ‖line G z t‖ ≤ B t) : MemLp (line G z) 2 volume :=
  hB.of_le_mul ((continuous_line hG hz).aestronglyMeasurable)
    (c := 1) (ae_of_all _ fun t => by simpa using (hbound t).trans (le_abs_self _))

theorem spectral_pairing_differentiable {a : ℝ} {G : ℂ → ℂ} {B : ℝ → ℝ} {h : ℝ → ℂ}
    (hG : DifferentiableOn ℂ G (vertical a)) (hB : MemLp B 2 volume)
    (hh : MemLp h 2 volume) (hbound : ∀ z ∈ strip a, ∀ t : ℝ, ‖line G z t‖ ≤ B t) :
    DifferentiableOn ℂ (fun z => ∫ t : ℝ, line G z t * conj (h t)) (strip a) := by
  intro z hz
  obtain ⟨R, hR, hsub⟩ := Metric.isOpen_iff.mp (isOpen_strip a) z hz
  let r := R/3
  have hr : 0 < r := by dsimp [r]; positivity
  have hball : ball z r ⊆ strip a :=
    (ball_subset_ball (by dsimp [r]; linarith)).trans hsub
  have hclosed : ∀ w ∈ ball z r, closedBall w r ⊆ strip a := by
    intro w hw v hv
    apply hsub
    exact mem_ball.mpr (lt_of_le_of_lt (dist_triangle v w z) (by
      have hv' := mem_closedBall.mp hv
      have hw' := mem_ball.mp hw
      dsimp [r] at hv' hw'
      linarith))
  have hI : Integrable (fun t : ℝ => B t * ‖h t‖) :=
    memLp_one_iff_integrable.mp (hB.mul hh.norm)
  have hI' : Integrable (fun t : ℝ => (B t / r) * ‖h t‖) := by
    convert hI.const_mul r⁻¹ using 1
    funext t
    rw [div_eq_mul_inv]
    ring
  have hm {v : ℂ} (hv : v ∈ strip a) :
      AEStronglyMeasurable (fun t : ℝ => line G v t * conj (h t)) volume :=
    (continuous_line hG.continuousOn hv).aestronglyMeasurable.mul
      (Complex.continuous_conj.comp_aestronglyMeasurable hh.aestronglyMeasurable)
  have hIz : Integrable (fun t : ℝ => line G z t * conj (h t)) := by
    refine hI.mono' (hm hz) (ae_of_all _ fun t => ?_)
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_right (hbound z hz t) (norm_nonneg _)
  have hd (w : ℂ) (hw : w ∈ ball z r) (t : ℝ) :
      ‖line (deriv G) w t‖ ≤ B t / r := by
    have hDiff : DifferentiableOn ℂ (fun w => line G w t) (strip a) :=
      fun v hv => (line_hasDerivAt hG hv t).differentiableAt.differentiableWithinAt
    rw [← (line_hasDerivAt hG (hball hw) t).deriv]
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
      (hDiff.diffContOnCl_ball (hclosed w hw)) fun v hv =>
        hbound v (hclosed w hw (sphere_subset_closedBall hv)) t
  have hdmeas : AEStronglyMeasurable (fun t : ℝ => line (deriv G) z t * conj (h t)) volume :=
    (continuous_line (hG.deriv (isOpen_vertical a)).continuousOn hz).aestronglyMeasurable.mul
      (Complex.continuous_conj.comp_aestronglyMeasurable hh.aestronglyMeasurable)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds z hr)
    ((show ∀ᶠ w in 𝓝 z, w ∈ ball z r from ball_mem_nhds z hr).mono
      fun w hw => hm (hball hw)) hIz hdmeas
    (ae_of_all _ fun t w hw => by
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul_of_nonneg_right (hd w hw t) (norm_nonneg _))
    hI' (ae_of_all _ fun t w hw => (line_hasDerivAt hG (hball hw) t).mul_const _)).2.differentiableAt.differentiableWithinAt

theorem norm_damped (F : ℝ → ℂ) (z : ℂ) (u : ℝ) :
    ‖damped F z u‖ = ‖F u‖ * Real.exp (-z.re*u) := by
  simp [damped, Complex.norm_exp, Complex.mul_re]

theorem time_pairing_differentiable {a b C : ℝ} {F g : ℝ → ℂ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hF : Measurable F)
    (hbound : ∀ u ∈ Icc 0 b, ‖F u‖ ≤ C) (hg : IntegrableOn g (Icc 0 b)) :
    DifferentiableOn ℂ (fun z => ∫ u in Icc 0 b, damped F z u * conj (g u)) (strip a) := by
  intro z hz
  let μ : Measure ℝ := volume.restrict (Icc 0 b)
  have hm (w : ℂ) :
      AEStronglyMeasurable (fun u => damped F w u * conj (g u)) μ := by
    have hg' : AEStronglyMeasurable g μ := hg.aestronglyMeasurable
    have hf' : Measurable (damped F w) := by unfold damped; fun_prop
    exact hf'.aestronglyMeasurable.mul (Complex.continuous_conj.comp_aestronglyMeasurable hg')
  have hdn {w : ℂ} (hw : w ∈ strip a) {u : ℝ} (hu : u ∈ Icc 0 b) :
      ‖damped F w u‖ ≤ C := by
    rw [norm_damped]
    refine (mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr ?_)).trans
      (hbound u hu)
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (ha.trans hw.1.le)) hu.1
  have hgI : Integrable g μ := hg
  have hIz : Integrable (fun u => damped F z u * conj (g u)) μ := by
    refine (hgI.norm.const_mul C).mono' (hm z)
      ((ae_restrict_mem measurableSet_Icc).mono fun u hu => ?_)
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_right (hdn hz hu) (norm_nonneg _)
  have hd (w : ℂ) (u : ℝ) : HasDerivAt (fun v => damped F v u * conj (g u))
      (-(u : ℂ) * (damped F w u * conj (g u))) w := by
    have h₁ := (((hasDerivAt_id w).neg).mul_const (u : ℂ)).cexp
    convert ((h₁.const_mul (F u)).mul_const (conj (g u))) using 1
    · rfl
    · unfold damped
      change -(u : ℂ) * (F u * cexp (-w * ↑u) * conj (g u)) =
        F u * (cexp (-w * ↑u) * (-1 * ↑u)) * conj (g u)
      ring
  have hdmeas : AEStronglyMeasurable (fun u : ℝ => -(u : ℂ) * (damped F z u * conj (g u))) μ :=
    (show Continuous (fun u : ℝ => -(u : ℂ)) by fun_prop).aestronglyMeasurable.mul (hm z)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le ((isOpen_strip a).mem_nhds hz)
    (Eventually.of_forall hm) hIz hdmeas
    ((ae_restrict_mem measurableSet_Icc).mono fun u hu w hw => by
      rw [norm_mul, norm_mul, Complex.norm_conj, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hu.1, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul hu.2 (hdn hw hu) (norm_nonneg _)
        hb) (norm_nonneg _))
    (hgI.norm.const_mul (b*C)) (Eventually.of_forall fun u w _ => hd w u)).2.differentiableAt.differentiableWithinAt

end

end CylinderBand.Mellin

#print axioms CylinderBand.Mellin.isOpen_vertical
#print axioms CylinderBand.Mellin.strip_eq
#print axioms CylinderBand.Mellin.isOpen_strip
#print axioms CylinderBand.Mellin.convex_strip
#print axioms CylinderBand.Mellin.line_arg_mem_vertical
#print axioms CylinderBand.Mellin.continuous_line
#print axioms CylinderBand.Mellin.line_hasDerivAt
#print axioms CylinderBand.Mellin.line_memLp
#print axioms CylinderBand.Mellin.spectral_pairing_differentiable
#print axioms CylinderBand.Mellin.norm_damped
#print axioms CylinderBand.Mellin.time_pairing_differentiable
