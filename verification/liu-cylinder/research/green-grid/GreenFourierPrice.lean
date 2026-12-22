import Mathlib

/-! The price is stable under a mean-preserving approximation on a finite interval. -/
noncomputable section
namespace GreenFourierPrice
open MeasureTheory Set

def J (U V : ℝ) (f : ℝ → ℝ) :=
  ((∫ x in Icc U V, |f x|) - |∫ x in Icc U V, f x|) / 2

variable {U V : ℝ}

theorem l1_l2 (h : ℝ → ℝ) (hu : U ≤ V) (hh : IntegrableOn h (Icc U V))
    (hs : IntegrableOn (fun x => h x ^ 2) (Icc U V)) :
    (∫ x in Icc U V, |h x|) ≤ Real.sqrt ((V-U) * ∫ x in Icc U V, h x ^ 2) := by
  rcases hu.eq_or_lt with rfl | lt
  · simp
  let t := (∫ x in Icc U V, |h x|)/(V-U)
  have hp := sub_pos.mpr lt
  have hc : IntegrableOn (fun _ : ℝ => t^2) (Icc U V) :=
    integrableOn_const (measure_Icc_lt_top.ne)
  unfold IntegrableOn at hh hs hc
  have hi := integral_mono (hh.abs.const_mul (2*t)) (hs.add hc)
    (show (fun x => 2*t*|h x|) ≤ (fun x => h x ^ 2) + (fun _ => t^2) from by
      intro x
      simp only [Pi.add_apply]
      nlinarith only [sq_nonneg (|h x| - t), sq_abs (h x)])
  simp only [Pi.add_apply] at hi
  rw [integral_const_mul, integral_add hs hc, setIntegral_const,
    Real.volume_real_Icc_of_le lt.le, smul_eq_mul] at hi
  apply Real.le_sqrt_of_sq_le
  have e : (∫ x in Icc U V, |h x|) = t*(V-U) := (div_mul_cancel₀ _ hp.ne').symm
  rw [e] at hi ⊢
  linarith only [mul_le_mul_of_nonneg_left hi hp.le]

theorem bound (f g : ℝ → ℝ) (hu : U ≤ V)
    (hf : IntegrableOn f (Icc U V)) (hg : IntegrableOn g (Icc U V))
    (he : (∫ x in Icc U V, f x) = ∫ x in Icc U V, g x)
    (hs : IntegrableOn (fun x => (f x - g x)^2) (Icc U V)) :
    |J U V f - J U V g| ≤ Real.sqrt ((V-U) * ∫ x in Icc U V, (f x - g x)^2) / 2 := by
  rw [J, J, he, ← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  unfold IntegrableOn at hf hg
  rw [← integral_sub hf.abs hg.abs]
  refine abs_integral_le_integral_abs.trans (le_trans ?_ (l1_l2 (f-g) hu (hf.sub hg) hs))
  exact integral_mono (hf.abs.sub hg.abs).abs (hf.sub hg).abs fun x =>
    abs_abs_sub_abs_le_abs_sub _ _

#print axioms l1_l2
#print axioms bound
end GreenFourierPrice
