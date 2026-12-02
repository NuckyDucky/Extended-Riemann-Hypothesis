import SuperZeta.MellinContinuation

namespace SuperZeta.CorrectionKernel

open Complex MeasureTheory Set
open scoped ComplexConjugate
noncomputable section

/-- The Mellin integral before multiplication by s sin(πs)/π is strictly
positive at each real input less than one, for positive inverse squared coupling. -/
theorem mellin_positive {q σ : ℝ} (hq : 0 < q) (hσ : σ < 1) :
    0 < (mellin (fun t : ℝ => Reference.logKernel q (Real.sqrt t)) (-(σ:ℂ))).re := by
  let f (t : ℝ) := (t:ℂ)^(-(σ:ℂ)-1) • Reference.logKernel q (Real.sqrt t)
  have hf : IntegrableOn f (Ioi (0:ℝ)) := Reference.correction_converges hq.le
    (by simpa using hσ : (σ:ℂ).re < 1)
  have hp (t : ℝ) (ht : 0 < t) : 0 < (f t).re := by
    have ha : 0 < Real.sqrt t / Real.cosh (Real.sqrt t) :=
      div_pos (Real.sqrt_pos.2 ht) (Real.cosh_pos _)
    have hl : 0 < Real.log (1 + q*(Real.sqrt t / Real.cosh (Real.sqrt t))^2) :=
      Real.log_pos (by linarith [mul_pos hq (sq_pos_of_pos ha)])
    have hreal : (t:ℂ)^(-(σ:ℂ)-1) = ((t^(-σ-1):ℝ):ℂ) := by
      rw [Complex.ofReal_cpow ht.le, Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_one]
    rw [show f t = (t:ℂ)^(-(σ:ℂ)-1) * Reference.logKernel q (Real.sqrt t) by rfl,
      hreal, Reference.logKernel, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_pos (Real.rpow_pos_of_pos ht _) hl
  have hi : IntegrableOn (fun t => (f t).re) (Ioi (0:ℝ)) :=
    Complex.reCLM.integrable_comp hf
  have ha : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] (fun t => (f t).re) :=
    (ae_restrict_iff' measurableSet_Ioi).2 <|
      Filter.Eventually.of_forall fun t ht => (hp t ht).le
  have hs : Ioi (0:ℝ) ⊆ Function.support (fun t => (f t).re) :=
    fun t ht => (hp t ht).ne'
  change 0 < (∫ t in Ioi (0:ℝ), f t).re
  have hr : (∫ t in Ioi (0:ℝ), (f t).re) = (∫ t in Ioi (0:ℝ), f t).re := integral_re hf
  rw [← hr]
  apply (integral_pos_iff_support_of_nonneg_ae ha hi).2
  apply lt_of_lt_of_le _ (measure_mono hs)
  rw [Measure.restrict_apply measurableSet_Ioi, inter_self, Real.volume_Ioi]
  exact ENNReal.zero_lt_top

/-- The entire coupling correction is strictly positive on the real interval (0,1). -/
theorem real_positive {q σ : ℝ} (hq : 0 < q) (hσ₀ : 0 < σ) (hσ₁ : σ < 1) :
    0 < (Reference.entireCorrection q (σ:ℂ)).re := by
  rw [Reference.entireCorrection_eq hq.le (by simpa using hσ₁), Reference.correction]
  rw [← Complex.ofReal_mul, ← Complex.ofReal_sin, ← Complex.ofReal_mul, ← Complex.ofReal_div]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hsin : 0 < Real.sin (Real.pi*σ) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hσ₀) (by nlinarith [Real.pi_pos])
  exact mul_pos (div_pos (mul_pos hσ₀ hsin) Real.pi_pos) (mellin_positive hq hσ₁)

/-- Conjugating the input conjugates the raw correction, using the real ray. -/
theorem correction_conj (q : ℝ) (s : ℂ) :
    Reference.correction q (conj s) = conj (Reference.correction q s) := by
  have hm : mellin (fun t : ℝ => Reference.logKernel q (Real.sqrt t)) (-(conj s)) =
      conj (mellin (fun t : ℝ => Reference.logKernel q (Real.sqrt t)) (-s)) := by
    rw [mellin, mellin, ← integral_conj]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have harg : (t:ℂ).arg ≠ Real.pi := by
      rw [Complex.arg_ofReal_of_nonneg (le_of_lt ht)]
      exact Real.pi_pos.ne
    change (t:ℂ)^(-(conj s)-1) * Reference.logKernel q (Real.sqrt t) =
      conj ((t:ℂ)^(-s-1) * Reference.logKernel q (Real.sqrt t))
    have hpow : conj ((t:ℂ)^(-s-1)) = (t:ℂ)^(-(conj s)-1) := by
      simpa using (Complex.conj_cpow (t:ℂ) (conj (-s-1)) harg).symm
    rw [map_mul, Reference.logKernel, Complex.conj_ofReal, hpow]
  simp only [Reference.correction, hm, map_mul, map_div₀, Complex.conj_ofReal,
    ← Complex.sin_conj]

/-- The conjugation relation for the entire correction throughout the convergent half-plane. -/
theorem entire_conj {q : ℝ} (hq : 0 ≤ q) {s : ℂ} (hs : s.re < 1) :
    Reference.entireCorrection q (conj s) = conj (Reference.entireCorrection q s) := by
  rw [Reference.entireCorrection_eq hq (by simpa using hs), Reference.entireCorrection_eq hq hs]
  exact correction_conj q s

#print axioms mellin_positive
#print axioms real_positive
#print axioms correction_conj
#print axioms entire_conj

end
end SuperZeta.CorrectionKernel
