import OddIntegerGeometry
import Mathlib.NumberTheory.Harmonic.ZetaAsymp

/-!
# The integer-grid difference at the origin

The factor s sin(πs) kills the constant and linear terms of J.
In the remaining product the logarithmic derivatives cancel.
-/
namespace SuperZeta.RelativeSeries
open UnitSpectrum Reference Filter Topology
noncomputable section
local notation "P" => (Real.pi : ℂ)

def gridDifference (s : ℂ) : ℂ :=
  continuation s - 2 * P ^ (-(2*s)) * riemannZeta (2*s)

theorem correction_at_zero : entireCorrection 1 0 = 0 := by
  rw [entireCorrection_eq (by norm_num) (by norm_num)]
  simp [correction]

theorem correction_deriv_zero : HasDerivAt (entireCorrection 1) 0 0 := by
  let g := fun s : ℂ =>
    Complex.sin (P*s) / P * (2 * mellin (logKernel 1) (-(2*s)))
  have hm : DifferentiableAt ℂ (mellin (logKernel 1)) (-(2*(0:ℂ))) := by
    have hq : (0:ℝ) ≤ 1 := by norm_num
    apply mellin_differentiableAt_of_isBigO_rpow_exp (by norm_num : (0:ℝ)<1)
      (kernel_locally_integrable hq) (kernel_at_top hq) (kernel_at_zero hq)
    norm_num
  have hg : DifferentiableAt ℂ g 0 := by
    unfold g
    fun_prop (disch := first | exact hm | exact_mod_cast Real.pi_ne_zero)
  have h : HasDerivAt (fun s : ℂ => s * g s) 0 0 := by
    have he : g 0 = 0 := by simp [g]
    convert (hasDerivAt_id' (0:ℂ)).mul hg.hasDerivAt using 1
    simp [he]
  apply h.congr_of_eventuallyEq
  filter_upwards [Complex.continuous_re.continuousAt.eventually
    (gt_mem_nhds (show (0:ℂ).re < 1 by norm_num))] with s hs
  rw [entireCorrection_eq (by norm_num) hs, correction, sqrt_transform]
  unfold g
  ring

theorem gridDifference_zero : gridDifference 0 = 1 := by
  norm_num [gridDifference, continuation, Spectrum.riemannFactor, correction_at_zero,
    riemannZeta_zero]

theorem gridDifference_deriv_zero : HasDerivAt gridDifference 0 0 := by
  have h := (hasDerivAt_id' (0:ℂ)).const_mul 2
  have hp := h.neg.const_cpow (c:=P) (Or.inl (by exact_mod_cast Real.pi_ne_zero))
  have ht := h.const_cpow (c:=(2:ℂ)) (Or.inl (by norm_num))
  have hz := (differentiableAt_riemannZeta (s:=2*(0:ℂ)) (by norm_num)).hasDerivAt.comp 0 h
  have hl : Complex.log (2 * P) = Complex.log P + Complex.log 2 := by
    rw [Complex.log_mul_ofReal _ Real.pi_pos _ (by norm_num), Complex.ofReal_log Real.pi_pos.le]
  unfold gridDifference continuation Spectrum.riemannFactor
  convert (correction_deriv_zero.add (((hp.const_mul 2).mul (ht.sub_const 1)).mul hz)).sub
    ((hp.const_mul 2).mul hz) using 1
  · funext s
    rfl
  · norm_num [Function.comp_def, riemannZeta_zero, deriv_riemannZeta_zero, hl]
    ring

end
end SuperZeta.RelativeSeries

#print axioms SuperZeta.RelativeSeries.correction_at_zero
#print axioms SuperZeta.RelativeSeries.correction_deriv_zero
#print axioms SuperZeta.RelativeSeries.gridDifference_zero
#print axioms SuperZeta.RelativeSeries.gridDifference_deriv_zero
