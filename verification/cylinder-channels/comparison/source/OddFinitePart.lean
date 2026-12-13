import OddHalf
import Mathlib.NumberTheory.Harmonic.ZetaAsymp

/-!
# Reading the constant term at the half-pole

I separate the contribution from the simple pole of zeta and the
derivative of the factor in the doubled coordinate. Only the residue
and the finite part of the corrected function are needed to recover
Euler's constant.
-/
namespace SuperZeta.OddScale
open GaussianSpectralTransfer Filter Topology
noncomputable section
local notation "P" => (Real.pi : ℂ)
local notation "G" => (Real.eulerMascheroniConstant : ℂ)

private def factorAt (w : ℂ) := 2 * P ^ (-w) * ((2:ℂ)^w - 1)

private theorem factor_one : factorAt 1 = 2 * P⁻¹ := by
  norm_num [factorAt,Complex.cpow_neg]

private theorem factor_deriv :
    HasDerivAt factorAt (2 * P⁻¹ * (2 * Complex.log 2 - Complex.log P)) 1 := by
  have h := hasDerivAt_id' (1:ℂ)
  have hp := h.neg.const_cpow (c:=P) (Or.inl (by exact_mod_cast Real.pi_ne_zero))
  have ht := h.const_cpow (c:=(2:ℂ)) (Or.inl (by norm_num))
  unfold factorAt
  convert (hp.const_mul 2).mul (ht.sub_const 1) using 1
  norm_num [Complex.cpow_neg]
  ring

private theorem double_punctured :
    Tendsto (fun s : ℂ => 2*s) (𝓝[≠] (1/2)) (𝓝[≠] 1) := by
  have h : ContinuousWithinAt (fun s : ℂ => 2*s) {1/2}ᶜ (1/2) :=
    (continuous_const.mul continuous_id).continuousWithinAt
  convert h.tendsto_nhdsWithin (s := {1/2}ᶜ) (t := {1}ᶜ) (by
    intro x hx
    simp only [Set.mem_compl_iff,Set.mem_singleton_iff] at hx ⊢
    intro hx'
    exact hx (by linear_combination hx'/2)) using 1
  norm_num

def finiteTerm : ℂ := 2 * P⁻¹ * (G + 2 * Complex.log 2 - Complex.log P)

def HasHalfConstant (f : ℂ → ℂ) (r a : ℂ) : Prop :=
  Tendsto (fun s : ℂ => f s - r / (s-1/2)) (𝓝[≠] (1/2)) (𝓝 a)

theorem corrected_constant : HasHalfConstant corrected P⁻¹ finiteTerm := by
  have hv := factor_deriv.continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s:={(1:ℂ)}ᶜ))
  have hs := hasDerivAt_iff_tendsto_slope.mp factor_deriv
  have hc := ((hv.mul tendsto_riemannZeta_sub_one_div).add hs).comp double_punctured
  rw [factor_one] at hc
  unfold HasHalfConstant finiteTerm
  convert hc using 1
  · funext s
    simp only [Function.comp_apply,slope_def_field, factor_one, corrected,
      UnitSpectrum.continuation, add_sub_cancel_left]
    change factorAt (2*s) * riemannZeta (2*s) - _ = _
    rw [show 2*s-1 = 2*(s-1/2) by ring]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  · congr 1
    ring

theorem full_constant :
    HasHalfConstant UnitSpectrum.continuation P⁻¹ (finiteTerm + Reference.entireCorrection 1 (1/2)) := by
  have hj := ((Reference.entireCorrection_differentiable (by norm_num : (0:ℝ) ≤ 1))
    (1/2:ℂ)).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:={(1/2:ℂ)}ᶜ))
  have hc := corrected_constant
  unfold HasHalfConstant at hc ⊢
  convert hc.add hj using 1
  funext s
  dsimp [corrected]
  ring

/-- The residue and the constant coefficient determine Euler's constant. -/
theorem recover_euler {r a : ℂ} (hr : HasHalfResidue corrected r)
    (ha : HasHalfConstant corrected r a) :
    a / (2*r) - 2 * Complex.log 2 + Complex.log r⁻¹ = G := by
  have hp := corrected_half
  unfold HasHalfResidue at hr hp
  have he := tendsto_nhds_unique hr hp
  subst r
  have hc := corrected_constant
  unfold HasHalfConstant at ha hc
  rw [tendsto_nhds_unique ha hc,finiteTerm,inv_inv]
  have hpi : P ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp
  ring

end
end SuperZeta.OddScale
#print axioms SuperZeta.OddScale.corrected_constant
#print axioms SuperZeta.OddScale.full_constant
#print axioms SuperZeta.OddScale.recover_euler
