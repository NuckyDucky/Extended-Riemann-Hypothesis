import DedekindPoleRemovedDottie
import Mathlib.Analysis.Calculus.LogDeriv

/-! The derivative at the removed Dedekind pole in terms of the actual
regularized mixed theta Mellin reading. -/

namespace FieldTarget

open ArtinPrimitiveRootsConjecture Complex Filter Set
open DedekindZetaZeroFree.AbelianQuotient
open scoped Topology

noncomputable section

private theorem completionFactor_differentiableAt (K : Type) [Field K] [NumberField K]
    {w : ℂ} (hw : 0 < w.re) : DifferentiableAt ℂ (dedekindGammaFactor K) w := by
  let d : ℂ := ((|NumberField.discr K| : ℤ) : ℂ)
  have hd0 : d ≠ 0 := by simp [d, NumberField.discr_ne_zero K]
  have hd : DifferentiableAt ℂ (fun z : ℂ => d ^ (z / 2)) w :=
    (differentiableAt_id.div_const (2 : ℂ)).const_cpow (Or.inl hd0)
  have hR : DifferentiableAt ℂ Complex.Gammaℝ w := by
    have h := (Complex.differentiable_Gammaℝ_inv w).inv
      (inv_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos hw))
    change DifferentiableAt ℂ (fun z => ((Complex.Gammaℝ z)⁻¹)⁻¹) w at h
    simpa only [inv_inv] using h
  have hC0 : Complex.Gammaℂ w ≠ 0 := by
    rw [Complex.Gammaℂ_def]
    exact mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.cpow_ne_zero_iff.mpr (Or.inl
        (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))))
      (Complex.Gamma_ne_zero_of_re_pos hw)
  have hC : DifferentiableAt ℂ Complex.Gammaℂ w := by
    have h := (Complex.differentiable_Gammaℂ_inv w).inv (inv_ne_zero hC0)
    change DifferentiableAt ℂ (fun z => ((Complex.Gammaℂ z)⁻¹)⁻¹) w at h
    simpa only [inv_inv] using h
  exact (hd.mul (hR.pow _)).mul (hC.pow _)

/-- The pole-removed continuation takes the Dirichlet class number residue at one. -/
theorem poleRemovedDedekind_at_one_eq_residue
    (K : Type) [Field K] [NumberField K] {F : ℂ → ℂ} (hF : IsPoleRemovedDedekindZeta K F) :
    F 1 = (NumberField.dedekindZeta_residue K : ℂ) := by
  have hCont : ContinuousAt F (1 : ℂ) := (hF.1 1).continuousAt
  have hLim : Tendsto (fun x : ℝ => F (x : ℂ)) (𝓝[>] 1) (𝓝 (F 1)) :=
    hCont.tendsto.comp (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  apply tendsto_nhds_unique hLim
  apply (NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT K).congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (hF.2 (x : ℂ) (by simpa using hx)).symm

/-- The closed form for the pole removal continues the mixed-theta identity
through one, with its constant term and pole sign fixed. -/
theorem poleRemovedDedekind_mul_gamma_mixedTheta
    (K : Type) [Field K] [NumberField K] {F : ℂ → ℂ} (hF : IsPoleRemovedDedekindZeta K F)
    {w : ℂ} (hw : 0 < w.re) :
    w * dedekindGammaFactor K w * F w =
      (Theta.mixedThetaPair K).f₀ + w * (w - 1) * (Theta.mixedThetaPair K).Λ₀ w := by
  let P := Theta.mixedThetaPair K
  let U : Set ℂ := Complex.re ⁻¹' Ioi (0 : ℝ)
  have hOpen : IsOpen U := Complex.continuous_re.isOpen_preimage _ isOpen_Ioi
  have hConnected : IsPreconnected U :=
    ((convex_Ioi (0 : ℝ)).linear_preimage Complex.reCLM.toLinearMap).isPreconnected
  let A (z : ℂ) := z * dedekindGammaFactor K z * F z
  let B (z : ℂ) := P.f₀ + z * (z - 1) * P.Λ₀ z
  have hA : DifferentiableOn ℂ A U := by
    intro z hz
    exact ((differentiableAt_id.mul (completionFactor_differentiableAt K hz)).mul
      (hF.1 z)).differentiableWithinAt
  have hB : Differentiable ℂ B := by
    exact (differentiable_const _).add
      ((differentiable_id.mul (differentiable_id.sub_const 1)).mul P.differentiable_Λ₀)
  have hStrip : IsOpen (Complex.re ⁻¹' Ioo (0 : ℝ) 1) :=
    Complex.continuous_re.isOpen_preimage _ isOpen_Ioo
  have hNear : A =ᶠ[𝓝 (1 / 2 : ℂ)] B := by
    filter_upwards [hStrip.mem_nhds (by norm_num : (1 / 2 : ℂ) ∈ Complex.re ⁻¹' Ioo (0 : ℝ) 1)]
      with z hz
    have h₀ : 0 < z.re := hz.1
    have h₁ : z.re < 1 := hz.2
    have hz1 : z ≠ 1 := by rintro rfl; norm_num at h₁
    have hEq := mixedTheta_completion_eq_sub K (mixedThetaContinuation_isDedekind K) z h₀ h₁
    dsimp only [A, B, P]
    rw [poleRemovedDedekind_eq_mul_continuation K hF hz1]
    linear_combination -hEq
  exact (hA.analyticOnNhd hOpen).eqOn_of_preconnected_of_eventuallyEq
    (hB.differentiableOn.analyticOnNhd hOpen) hConnected
    (by norm_num [U] : (1 / 2 : ℂ) ∈ U) hNear hw

/-- The theta constant is the actual Dedekind residue with the completion factor. -/
theorem mixedTheta_constant_eq_gamma_mul_residue
    (K : Type) [Field K] [NumberField K] {F : ℂ → ℂ} (hF : IsPoleRemovedDedekindZeta K F) :
    (Theta.mixedThetaPair K).f₀ =
      dedekindGammaFactor K 1 * (NumberField.dedekindZeta_residue K : ℂ) := by
  have h := poleRemovedDedekind_mul_gamma_mixedTheta K hF (w := 1) (by norm_num)
  simpa only [one_mul, sub_self, zero_mul, add_zero, poleRemovedDedekind_at_one_eq_residue K hF]
    using h.symm

/-- Logarithmic derivative of the actual pole-removed Dedekind zeta at one.
The derivative of the cleared Mellin term contributes its value, without
differentiating the regularized integral. -/
theorem logDeriv_poleRemovedDedekind_at_one_eq_mixedTheta
    (K : Type) [Field K] [NumberField K] {F : ℂ → ℂ} (hF : IsPoleRemovedDedekindZeta K F) :
    logDeriv F 1 = (Theta.mixedThetaPair K).Λ₀ 1 / (Theta.mixedThetaPair K).f₀
      - 1 - logDeriv (dedekindGammaFactor K) 1 := by
  let P := Theta.mixedThetaPair K
  let B (z : ℂ) := P.f₀ + z * (z - 1) * P.Λ₀ z
  let D (z : ℂ) := z * dedekindGammaFactor K z
  have hF1 : F 1 ≠ 0 := by
    rw [poleRemovedDedekind_at_one_eq_residue K hF]
    exact_mod_cast NumberField.dedekindZeta_residue_ne_zero K
  have hA1 : dedekindGammaFactor K 1 ≠ 0 := dedekindGammaFactor_ne_zero K (by norm_num)
  have hA_diff := completionFactor_differentiableAt K (w := 1) (by norm_num)
  have hD_diff : DifferentiableAt ℂ D 1 := differentiableAt_id.mul hA_diff
  have hD1 : D 1 ≠ 0 := by simpa only [D, one_mul] using hA1
  have hPoly : HasDerivAt (fun z : ℂ => z * (z - 1)) 1 1 := by
    have h := (hasDerivAt_id (1 : ℂ)).mul ((hasDerivAt_id (1 : ℂ)).sub_const 1)
    change HasDerivAt (fun z : ℂ => z * (z - 1)) _ 1 at h
    simpa using h
  have hB' : HasDerivAt B (P.Λ₀ 1) 1 := by
    simpa [B] using (hPoly.mul (P.differentiable_Λ₀ 1).hasDerivAt).const_add P.f₀
  have hEq : (fun z => D z * F z) =ᶠ[𝓝 (1 : ℂ)] B := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by norm_num : 0 < (1 : ℂ).re)] with z hz
    exact poleRemovedDedekind_mul_gamma_mixedTheta K hF hz
  have hSum := logDeriv_fun_mul (f := D) (g := F) 1 hD1 hF1 hD_diff (hF.1 1)
  rw [(logDeriv_congr_nhds hEq).eq_of_nhds] at hSum
  have hD_log : logDeriv D 1 = 1 + logDeriv (dedekindGammaFactor K) 1 := by
    change logDeriv (fun z => id z * dedekindGammaFactor K z) 1 = _
    rw [logDeriv_fun_mul (f := id) 1 one_ne_zero hA1 differentiableAt_id hA_diff]
    simp
  calc
    logDeriv F 1 = logDeriv B 1 - logDeriv D 1 := by linear_combination -hSum
    _ = P.Λ₀ 1 / P.f₀ - 1 - logDeriv (dedekindGammaFactor K) 1 := by
      rw [logDeriv_apply B, hB'.deriv, hD_log]
      simp only [B, sub_self, mul_zero, zero_mul, add_zero]
      ring

/-- In the completed quotient, the same two Mellin constants give the
logarithmic derivative at one directly. -/
theorem logDeriv_completed_poleRemovedDedekind_ratio_at_one_eq_mixedTheta
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    {F G : ℂ → ℂ} (hF : IsPoleRemovedDedekindZeta K F) (hG : IsPoleRemovedDedekindZeta L G) :
    logDeriv (fun w => (dedekindGammaFactor L w * G w) / (dedekindGammaFactor K w * F w)) 1 =
      (Theta.mixedThetaPair L).Λ₀ 1 / (Theta.mixedThetaPair L).f₀ -
        (Theta.mixedThetaPair K).Λ₀ 1 / (Theta.mixedThetaPair K).f₀ := by
  have hData (M : Type) [Field M] [NumberField M] {Z : ℂ → ℂ}
      (hZ : IsPoleRemovedDedekindZeta M Z) :
      let H (w : ℂ) := dedekindGammaFactor M w * Z w
      DifferentiableAt ℂ H 1 ∧ H 1 ≠ 0 ∧
        logDeriv H 1 = (Theta.mixedThetaPair M).Λ₀ 1 / (Theta.mixedThetaPair M).f₀ - 1 := by
    have hGamma : dedekindGammaFactor M 1 ≠ 0 := dedekindGammaFactor_ne_zero M (by norm_num)
    have hGammaDiff := completionFactor_differentiableAt M (w := 1) (by norm_num)
    have hZ1 : Z 1 ≠ 0 := by
      rw [poleRemovedDedekind_at_one_eq_residue M hZ]
      exact_mod_cast NumberField.dedekindZeta_residue_ne_zero M
    refine ⟨hGammaDiff.mul (hZ.1 1), mul_ne_zero hGamma hZ1, ?_⟩
    rw [logDeriv_fun_mul 1 hGamma hZ1 hGammaDiff (hZ.1 1),
      logDeriv_poleRemovedDedekind_at_one_eq_mixedTheta M hZ]
    ring
  obtain ⟨hKDiff, hK0, hKLog⟩ := hData K hF
  obtain ⟨hLDiff, hL0, hLLog⟩ := hData L hG
  rw [logDeriv_fun_div 1 hL0 hK0 hLDiff hKDiff, hLLog, hKLog]
  ring

#check @poleRemovedDedekind_mul_gamma_mixedTheta
#check @logDeriv_poleRemovedDedekind_at_one_eq_mixedTheta
#check @logDeriv_completed_poleRemovedDedekind_ratio_at_one_eq_mixedTheta
#print axioms poleRemovedDedekind_at_one_eq_residue
#print axioms poleRemovedDedekind_mul_gamma_mixedTheta
#print axioms mixedTheta_constant_eq_gamma_mul_residue
#print axioms logDeriv_poleRemovedDedekind_at_one_eq_mixedTheta
#print axioms logDeriv_completed_poleRemovedDedekind_ratio_at_one_eq_mixedTheta

end
end FieldTarget
