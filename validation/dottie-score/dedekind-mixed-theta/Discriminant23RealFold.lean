import Discriminant23ClassLogDerivative
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The archived theta inequalities give strict positivity of the actual
completed class factor on the real axis. -/

namespace FieldTarget

open MeasureTheory Set
open scoped NumberField

noncomputable section

private theorem discriminant23_theta_difference_pos {q : ℝ}
    (hq : 0 < q) (hqu : q ≤ 3 / 11) :
    0 < classThetaStar discriminant23PrincipalForm q -
      classThetaStar discriminant23OtherForm q := by
  obtain ⟨hp, _, _, hn⟩ := discriminant23_classThetaStar_bounds hq.le hqu
  linarith

theorem discriminant23_characterFold_re_pos_ofReal (r : ℝ) :
    0 < (discriminant23CharacterFold (r : ℂ)).re := by
  let w : ℂ := r
  let f : ℝ → ℂ := fun t => discriminant23FoldWeight w t *
    (discriminant23ClassKernel 1 t - discriminant23ClassKernel discriminant23NormTwoClass t)
  have h₁ := discriminant23_fold_integrable 1 w
  have h₂ := discriminant23_fold_integrable discriminant23NormTwoClass w
  have hf : IntegrableOn f (Ioi (1 : ℝ)) := by
    refine (h₁.sub h₂).congr_fun (fun t _ => ?_) measurableSet_Ioi
    exact (mul_sub (discriminant23FoldWeight w t) (discriminant23ClassKernel 1 t)
      (discriminant23ClassKernel discriminant23NormTwoClass t)).symm
  have hFold : discriminant23CharacterFold w = ∫ t in Ioi (1 : ℝ), f t := by
    rw [discriminant23CharacterFold, discriminant23_classLambdaZero_eq_fold,
      discriminant23_classLambdaZero_eq_fold, ← integral_sub h₁ h₂]
    simp only [f, mul_sub]
  have hpos (t : ℝ) (ht : t ∈ Ioi (1 : ℝ)) : 0 < (f t).re := by
    have ht₁ : 1 < t := ht
    have ht₀ : 0 < t := zero_lt_one.trans ht₁
    let q := Real.exp (-discriminant23ThetaScale * t)
    have hq₀ : 0 < q := Real.exp_pos _
    have hScale : 0 ≤ discriminant23ThetaScale :=
      (by norm_num : (0 : ℝ) ≤ 13 / 10).trans discriminant23_thetaScale_interval.1
    have hq₁ : q ≤ Real.exp (-discriminant23ThetaScale) := by
      apply Real.exp_le_exp.mpr
      simpa only [mul_one] using mul_le_mul_of_nonpos_left ht₁.le (neg_nonpos.mpr hScale)
    have hqu := hq₁.trans discriminant23_thetaExp_interval.2
    have hDiff := discriminant23_theta_difference_pos hq₀ hqu
    have hKernel : discriminant23ClassKernel 1 t -
        discriminant23ClassKernel discriminant23NormTwoClass t =
        ((classThetaStar discriminant23PrincipalForm q -
          classThetaStar discriminant23OtherForm q : ℝ) : ℂ) := by
      rw [Complex.ofReal_sub]
      simp [discriminant23ClassKernel, discriminant23_normTwoClass_ne_one, q]
    change 0 < (discriminant23FoldWeight (r : ℂ) t *
      (discriminant23ClassKernel 1 t - discriminant23ClassKernel discriminant23NormTwoClass t)).re
    rw [hKernel, discriminant23FoldWeight, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      ← Complex.ofReal_neg,
      ← Complex.ofReal_cpow ht₀.le, ← Complex.ofReal_cpow ht₀.le]
    simp only [← Complex.ofReal_add, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_pos (add_pos (Real.rpow_pos_of_pos ht₀ _) (Real.rpow_pos_of_pos ht₀ _)) hDiff
  have hReal : IntegrableOn (fun t => (f t).re) (Ioi (1 : ℝ)) := by
    simpa only [RCLike.re_eq_complex_re] using hf.re
  have hAe : 0 ≤ᵐ[volume.restrict (Ioi (1 : ℝ))] (fun t => (f t).re) := by
    apply (ae_restrict_iff' measurableSet_Ioi).2
    exact Filter.Eventually.of_forall fun t ht => (hpos t ht).le
  have hSupport : Function.support (fun t => (f t).re) ∩ Ioi (1 : ℝ) = Ioi 1 :=
    inter_eq_right.mpr fun t ht => (hpos t ht).ne'
  have hInt : 0 < ∫ t in Ioi (1 : ℝ), (f t).re := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae hAe hReal, hSupport]
    simp
  have hRe : (∫ t in Ioi (1 : ℝ), (f t).re) = (∫ t in Ioi (1 : ℝ), f t).re := by
    simpa only [RCLike.re_eq_complex_re] using integral_re hf
  change 0 < (discriminant23CharacterFold w).re
  rw [hFold, ← hRe]
  exact hInt

theorem discriminant23_classFactor_ne_zero_of_real {w : ℂ}
    (hw : 0 < w.re) (him : w.im = 0) :
    discriminant23ClassFactor w ≠ 0 := by
  intro hz
  have hFold := (discriminant23_classFactor_zero_iff_fold hw).mp hz
  have heq : (w.re : ℂ) = w := Complex.ext rfl him.symm
  have hp := discriminant23_characterFold_re_pos_ofReal w.re
  rw [heq, hFold, Complex.zero_re] at hp
  exact (lt_irrefl _ hp)

#print axioms discriminant23_characterFold_re_pos_ofReal
#print axioms discriminant23_classFactor_ne_zero_of_real

end
end FieldTarget
