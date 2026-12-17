import Mathlib.Analysis.MellinTransform
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Defs

/-! The Dirichlet kernel sum and its Mellin transform. The generic parts
of GaussianVaughanMellinSeries and GaussianVaughanPrimeInversion are
used here without the Gaussian coefficient and contour imports. -/

namespace SuperZetaResearch.MellinDirichletKernel

open Complex Filter MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

private theorem mellin_div_input (g : ℝ → ℂ) (z : ℂ) {a : ℝ} (ha : 0 < a) :
    mellin (fun x => g (a / x)) (-z) = (a : ℂ) ^ (-z) * mellin g z := by
  calc
    mellin (fun x => g (a / x)) (-z) =
        mellin (fun x => (fun t : ℝ => g (a * t)) x⁻¹) (-z) := by
      simp only [div_eq_mul_inv]
    _ = mellin (fun x => g (a * x)) z := by
      rw [mellin_comp_inv (fun t => g (a * t)), neg_neg]
    _ = _ := mellin_comp_mul_left g z ha

private theorem mellinConvergent_div_input {g : ℝ → ℂ} {z : ℂ}
    (hg : MellinConvergent g z) {a : ℝ} (ha : 0 < a) :
    MellinConvergent (fun x => g (a / x)) (-z) := by
  have hM := (MellinConvergent.comp_mul_left ha).2 hg
  have hInv := (MellinConvergent.comp_rpow (f := fun x => g (a * x)) (s := -z)
    (a := (-1 : ℝ)) (by norm_num)).2 (by simpa using hM)
  simpa only [Real.rpow_neg_one, div_eq_mul_inv] using hInv

private theorem mellin_integral_norm_cast (g : ℝ → ℂ) (z : ℂ) :
    (↑(∫ x in Ioi (0 : ℝ), ‖(x : ℂ) ^ (z - 1) * g x‖) : ℂ) =
      mellin (fun x => (‖g x‖ : ℂ)) (z.re : ℂ) := by
  rw [← integral_complex_ofReal, mellin]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  change 0 < x at hx
  change (‖(x : ℂ) ^ (z - 1) * g x‖ : ℂ) = (x : ℂ) ^ ((z.re : ℂ) - 1) • (‖g x‖ : ℂ)
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hx, ofReal_mul, smul_eq_mul,
    ofReal_cpow hx.le, sub_re, one_re, ofReal_sub, ofReal_one]

private theorem mellin_div_input_norm (g : ℝ → ℂ) (z : ℂ) {a : ℝ} (ha : 0 < a) :
    (∫ x in Ioi (0 : ℝ), ‖(x : ℂ) ^ (-z - 1) * g (a / x)‖) =
      a ^ (-z.re) * ∫ x in Ioi (0 : ℝ), ‖(x : ℂ) ^ (z - 1) * g x‖ := by
  apply Complex.ofReal_injective
  rw [mellin_integral_norm_cast (fun x => g (a / x)) (-z), neg_re, ofReal_neg,
    mellin_div_input (fun x => (‖g x‖ : ℂ)) (z.re : ℂ) ha, ofReal_mul,
    ofReal_cpow ha.le, ofReal_neg,
    mellin_integral_norm_cast]

def dirichletKernelSum (a : ArithmeticFunction ℂ) (H : ℝ → ℂ) (v : ℝ) : ℂ :=
  ∑' n : ℕ, a n * H (n * v)

private theorem dirichletKernelSum_div_hasMellin (a : ArithmeticFunction ℂ)
    {H : ℝ → ℂ} {z m : ℂ} (hH : HasMellin H z m)
    (ha : LSeriesSummable a (z.re : ℂ)) :
    HasMellin (fun x : ℝ => ∑' n : ℕ, a n * H (n / x)) (-z)
      (m * LSeries a z) := by
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  let F (n : ℕ) (x : ℝ) : ℂ :=
    a n * ((x : ℂ) ^ (-z - 1) * H (n / x))
  have hInt (n : ℕ) : Integrable (F n) μ := by
    by_cases hn : n = 0
    · subst n
      simp [F]
    have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    simpa only [F, μ, IntegrableOn, MellinConvergent, smul_eq_mul, mul_left_comm] using
      (mellinConvergent_div_input hH.1 hn₀).const_smul (a n)
  let I := ∫ x in Ioi (0 : ℝ), ‖(x : ℂ) ^ (z - 1) * H x‖
  have hNorm (n : ℕ) : (∫ x, ‖F n x‖ ∂μ) =
      ‖LSeries.term a (z.re : ℂ) n‖ * I := by
    by_cases hn : n = 0
    · subst n
      simp [F]
    have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    simp only [F, μ, norm_mul (a n), integral_const_mul]
    rw [mellin_div_input_norm H z hn₀, LSeries.term_of_ne_zero hn, norm_div,
      ← Complex.ofReal_natCast, norm_cpow_eq_rpow_re_of_pos hn₀, ofReal_re,
      Real.rpow_neg hn₀.le, div_eq_mul_inv]
    unfold I
    ring
  have hNormSum : Summable (fun n => ∫ x, ‖F n x‖ ∂μ) := by
    simp_rw [hNorm]
    exact ha.norm.mul_right I
  have hENorm (n : ℕ) :
      (∫⁻ x, ‖F n x‖ₑ ∂μ) = ‖(∫ x, ‖F n x‖ ∂μ)‖ₑ := by
    simp only [enorm_eq_nnnorm]
    rw [lintegral_coe_eq_integral _ (hInt n).norm, ENNReal.coe_nnreal_eq, coe_nnnorm,
      Real.norm_of_nonneg (integral_nonneg fun x => norm_nonneg (F n x))]
    simp only [coe_nnnorm]
  have hSummableLIntegral : (∑' n, ∫⁻ x, ‖F n x‖ₑ ∂μ) ≠ ∞ := by
    simp_rw [hENorm]
    exact ENNReal.tsum_coe_ne_top_iff_summable.2 (NNReal.summable_coe.1 hNormSum.abs)
  have hIntSum : Integrable (fun x => ∑' n, F n x) μ := by
    refine ⟨(AEMeasurable.tsum (fun n => (hInt n).1.aemeasurable)).aestronglyMeasurable,
      hasFiniteIntegral_iff_enorm.2 ?_⟩
    apply lt_of_le_of_lt (lintegral_mono fun x => enorm_tsum_le_tsum_enorm (f := fun n => F n x))
    rw [lintegral_tsum (fun n => (hInt n).1.aemeasurable.enorm)]
    exact lt_top_iff_ne_top.mpr hSummableLIntegral
  have hPoint : EqOn (fun x => ∑' n, F n x)
      (fun x : ℝ => (x : ℂ) ^ (-z - 1) • (∑' n : ℕ, a n * H (n / x))) (Ioi 0) := by
    intro x _
    simp only [smul_eq_mul, ← tsum_mul_left, F, mul_left_comm]
  refine ⟨(show IntegrableOn (fun x => ∑' n, F n x) (Ioi (0 : ℝ)) volume from hIntSum).congr_fun
    hPoint measurableSet_Ioi, ?_⟩
  have hterm (n : ℕ) :
      (∫ x, F n x ∂μ) =
        m * LSeries.term a z n := by
    by_cases hn : n = 0
    · subst n
      simp [F]
    have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    change (∫ x in Ioi (0 : ℝ), a n *
      ((x : ℂ) ^ (-z - 1) * H (n / x))) = _
    rw [integral_const_mul]
    change a n * mellin (fun x => H ((n : ℝ) / x)) (-z) = _
    rw [mellin_div_input H z hn₀, hH.2, LSeries.term_of_ne_zero hn, Complex.ofReal_natCast,
      Complex.cpow_neg, div_eq_mul_inv]
    ring
  calc
    mellin (fun x : ℝ => ∑' n : ℕ, a n * H (n / x)) (-z) =
        ∫ x, (∑' n, F n x) ∂μ :=
      setIntegral_congr_fun measurableSet_Ioi hPoint.symm
    _ = ∑' n, ∫ x, F n x ∂μ := (integral_tsum_of_summable_integral_norm hInt hNormSum).symm
    _ = m * LSeries a z := by simp only [hterm, tsum_mul_left, LSeries]

/-- Absolute convergence lets the Mellin transform of a dilated kernel
sum read the full Dirichlet coefficient sequence. -/
theorem dirichletKernelSum_hasMellin (a : ArithmeticFunction ℂ)
    {H : ℝ → ℂ} {z m : ℂ} (hH : HasMellin H z m)
    (ha : LSeriesSummable a (z.re : ℂ)) :
    HasMellin (dirichletKernelSum a H) z (m * LSeries a z) := by
  let f (x : ℝ) := ∑' n : ℕ, a n * H (n / x)
  have hf : HasMellin f (-z) (m * LSeries a z) :=
    dirichletKernelSum_div_hasMellin a hH ha
  have hinv : HasMellin (fun x => f x⁻¹) (-(-z)) (m * LSeries a z) := by
    refine ⟨?_, ?_⟩
    · simpa only [one_div] using mellinConvergent_div_input hf.1 (a := 1) one_pos
    · rw [mellin_comp_inv, neg_neg]
      exact hf.2
  change HasMellin (fun x : ℝ => ∑' n : ℕ, a n * H (n * x)) z (m * LSeries a z)
  simpa only [f, div_inv_eq_mul, neg_neg] using hinv

theorem dirichletKernelSum_continuousAt_of_power
    {a : ArithmeticFunction ℂ} {H : ℝ → ℂ} {s D x : ℝ}
    (hs : 0 ≤ s) (hD : 0 ≤ D) (hx : 0 < x)
    (hH₀ : ContinuousOn H (Ioi 0))
    (hH : ∀ v > 0, ‖H v‖ ≤ D * v ^ (-s))
    (ha : LSeriesSummable a (s : ℂ)) :
    ContinuousAt (dirichletKernelSum a H) x := by
  let b := x / 2
  have hb : 0 < b := by dsimp [b]; positivity
  have hbx : x ∈ Ioi b := by dsimp [b]; exact half_lt_self hx
  have hterm (n : ℕ) : ContinuousOn (fun v : ℝ => a n * H ((n : ℝ) * v)) (Ioi b) := by
    by_cases hn : n = 0
    · subst n
      simpa only [ArithmeticFunction.map_zero, zero_mul] using continuousOn_const
    have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    exact continuousOn_const.mul
      (hH₀.comp ((continuous_const.mul continuous_id).continuousOn)
        (fun v hv => mul_pos hn₀ (hb.trans hv)))
  have hbound (n : ℕ) (v : ℝ) (hv : v ∈ Ioi b) :
      ‖a n * H ((n : ℝ) * v)‖ ≤ (D * b ^ (-s)) * ‖LSeries.term a (s : ℂ) n‖ := by
    by_cases hn : n = 0
    · subst n
      simp
    have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hv₀ : 0 < v := hb.trans hv
    have hpow := Real.rpow_le_rpow_of_nonpos hb (le_of_lt hv) (neg_nonpos.mpr hs)
    have hL : ‖LSeries.term a (s : ℂ) n‖ = ‖a n‖ * (n : ℝ) ^ (-s) := by
      rw [LSeries.term_of_ne_zero hn, norm_div, ← Complex.ofReal_natCast,
        norm_cpow_eq_rpow_re_of_pos hn₀, ofReal_re, Real.rpow_neg hn₀.le, div_eq_mul_inv]
    calc
      _ ≤ ‖a n‖ * (D * ((n : ℝ) * v) ^ (-s)) := by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hH _ (mul_pos hn₀ hv₀)) (norm_nonneg _)
      _ = (D * v ^ (-s)) * ‖LSeries.term a (s : ℂ) n‖ := by
        rw [Real.mul_rpow hn₀.le hv₀.le, hL]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hD) (norm_nonneg _)
  exact (continuousOn_tsum hterm (ha.norm.mul_left _) hbound).continuousAt
    (isOpen_Ioi.mem_nhds hbx)

#print axioms SuperZetaResearch.MellinDirichletKernel.dirichletKernelSum_hasMellin
#print axioms SuperZetaResearch.MellinDirichletKernel.dirichletKernelSum_continuousAt_of_power

end
end SuperZetaResearch.MellinDirichletKernel
