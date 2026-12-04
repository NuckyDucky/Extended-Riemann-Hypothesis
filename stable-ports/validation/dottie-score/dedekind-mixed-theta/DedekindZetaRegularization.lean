import DedekindMixedTheta
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Analysis.Calculus.LogDeriv

/-! Remove the simple pole in the field and rational zeta readings before
comparing their logarithmic derivatives. -/

namespace FieldTarget

open ArtinPrimitiveRootsConjecture Complex Filter
open DedekindZetaZeroFree.AbelianQuotient
open DedekindZetaZeroFree.Hecke (poleCleared poleCleared_differentiable poleCleared_eq)
open scoped Topology

noncomputable section

/-- The pole-removed Dedekind continuation is entire for any number field. -/
theorem exists_entire_dedekind_regularization
    {K : Type*} [Field K] [NumberField K] {Z : ℂ → ℂ} (hZ : IsDedekindZeta K Z) :
    ∃ R : ℂ → ℂ, Differentiable ℂ R ∧ ∀ w ≠ 1, R w = (w - 1) * Z w := by
  have hSmall (F : Type) [Field F] [NumberField F] :
      ∃ W : ℂ → ℂ, IsDedekindZeta F W ∧
        ∃ R : ℂ → ℂ, Differentiable ℂ R ∧ ∀ w ≠ 1, R w = (w - 1) * W w := by
    let P : WeakFEPair ℂ := Theta.mixedThetaPair F
    have hP : P.k = 1 := Theta.mixedThetaPair_k F
    obtain ⟨u, hu, hqu⟩ := entire_division_at_zero (zetaGammaReciprocal F)
      (zetaGammaReciprocal_differentiable F) (zetaGammaReciprocal_zero F)
    let R : ℂ → ℂ := fun w ↦ u w * poleCleared P w
    let W : ℂ → ℂ := fun w ↦ R w / (w - 1)
    have hR : Differentiable ℂ R := hu.mul (poleCleared_differentiable P hP)
    have hEq (w : ℂ) (hw : 1 < w.re) : R w = (w - 1) * NumberField.dedekindZeta F w := by
      have hw0 : w ≠ 0 := by rintro rfl; norm_num at hw
      have hw1 : w ≠ 1 := by rintro rfl; norm_num at hw
      have hMellin : P.Λ w = zetaGammaFactor F w * NumberField.dedekindZeta F w :=
        (P.hasMellin (s := w) (by rwa [hP])).2.symm.trans (Theta.hasMellin_mixedThetaPair F hw).2
      change u w * poleCleared P w = _
      rw [poleCleared_eq P hP w hw0 hw1, hMellin]
      calc
        _ = (w - 1) * ((w * u w * zetaGammaFactor F w) * NumberField.dedekindZeta F w) := by ring
        _ = _ := by rw [← hqu, zetaGammaReciprocal_mul_factor F w hw, one_mul]
    refine ⟨W, ⟨?_, ?_⟩, R, hR, ?_⟩
    · intro w hw
      have hdiff : DifferentiableAt ℂ (fun z : ℂ ↦ z - 1) w := by fun_prop
      exact ((hR w).div hdiff (sub_ne_zero.mpr hw)).differentiableWithinAt
    · intro w hw
      have hw1 : w ≠ 1 := by rintro rfl; norm_num at hw
      change R w / (w - 1) = _
      rw [hEq w hw, mul_comm, mul_div_cancel_right₀ _ (sub_ne_zero.mpr hw1)]
    · intro w hw
      change R w = (w - 1) * (R w / (w - 1))
      rw [mul_comm, div_mul_cancel₀ _ (sub_ne_zero.mpr hw)]
  obtain ⟨W, hW, R, hR, hEq⟩ := exists_dedekind_continuation_of_small_fields (K := K)
    (fun W ↦ ∃ R : ℂ → ℂ, Differentiable ℂ R ∧ ∀ w ≠ 1, R w = (w - 1) * W w) hSmall
  refine ⟨R, hR, fun w hw ↦ ?_⟩
  rw [hEq w hw, continuation_eq_off_one hZ hW hw]

/-- The pole-removed Riemann zeta with its analytic value at one. -/
abbrev riemannZetaRegularized : ℂ → ℂ :=
  DirichletCharacter.LFunctionTrivChar₁ 1

theorem differentiable_riemannZetaRegularized :
    Differentiable ℂ riemannZetaRegularized :=
  DirichletCharacter.differentiable_LFunctionTrivChar₁ 1

theorem riemannZetaRegularized_eq_mul {w : ℂ} (hw : w ≠ 1) :
    riemannZetaRegularized w = (w - 1) * riemannZeta w := by
  rw [riemannZetaRegularized, DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hw,
    DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta (N := 1) hw]
  simp

theorem riemannZetaRegularized_ne_zero (hRH : RiemannHypothesis)
    {w : ℂ} (hw : 1 / 2 < w.re) : riemannZetaRegularized w ≠ 0 := by
  by_cases h1 : w = 1
  · rw [h1]
    exact DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero 1
  have htriv : ¬ ∃ n : ℕ, w = -2 * (n + 1) := by
    rintro ⟨n, he⟩
    have h := congrArg Complex.re he
    norm_num at h
    linarith
  rw [riemannZetaRegularized_eq_mul h1]
  exact mul_ne_zero (sub_ne_zero.mpr h1) (fun hz ↦ (ne_of_gt hw) (hRH w hz htriv h1))

/-- The additive logarithmic derivative contribution of the pole-removing
factor is the same for both zetas on the convergence half-plane. -/
theorem logDeriv_dedekind_regularization_sub_riemann {K : Type*} [Field K] [NumberField K]
    {Z R : ℂ → ℂ} (hZ : IsDedekindZeta K Z)
    (hR : ∀ w ≠ 1, R w = (w - 1) * Z w)
    {s : ℂ} (hs : 1 < s.re) (hK : NumberField.dedekindZeta K s ≠ 0) (hQ : riemannZeta s ≠ 0) :
    logDeriv R s - logDeriv riemannZetaRegularized s =
      logDeriv (NumberField.dedekindZeta K) s - logDeriv riemannZeta s := by
  have hs1 : s ≠ 1 := by rintro rfl; norm_num at hs
  have hA : {w : ℂ | 1 < w.re} ∈ 𝓝 s :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs
  have hEq : Z =ᶠ[𝓝 s] NumberField.dedekindZeta K := by
    filter_upwards [hA] with w hw using hZ.2 w hw
  have hKdiff : DifferentiableAt ℂ (NumberField.dedekindZeta K) s :=
    (hZ.1.differentiableAt (isOpen_compl_singleton.mem_nhds hs1)).congr_of_eventuallyEq hEq.symm
  have hNearK : R =ᶠ[𝓝 s] fun w ↦ (w - 1) * NumberField.dedekindZeta K w := by
    filter_upwards [hEq, isOpen_ne.mem_nhds hs1] with w hEq' hw
    rw [hR w hw, hEq']
  have hNearQ : riemannZetaRegularized =ᶠ[𝓝 s] fun w ↦ (w - 1) * riemannZeta w := by
    filter_upwards [isOpen_ne.mem_nhds hs1] with w hw using riemannZetaRegularized_eq_mul hw
  have hsub : DifferentiableAt ℂ (fun w : ℂ ↦ w - 1) s := by fun_prop
  have hsubne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  rw [(logDeriv_congr_nhds hNearK).eq_of_nhds, (logDeriv_congr_nhds hNearQ).eq_of_nhds,
    logDeriv_fun_mul (f := fun w : ℂ ↦ w - 1) s hsubne hK hsub hKdiff,
    logDeriv_fun_mul (f := fun w : ℂ ↦ w - 1) s hsubne hQ hsub (differentiableAt_riemannZeta hs1)]
  ring

#print axioms exists_entire_dedekind_regularization
#print axioms riemannZetaRegularized_ne_zero
#print axioms logDeriv_dedekind_regularization_sub_riemann

end
end FieldTarget
