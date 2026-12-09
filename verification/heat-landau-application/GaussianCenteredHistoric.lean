import DedekindRationalLogDerivative
import DedekindZetaRegularization
import RationalPrimePowers
import Mathlib.NumberTheory.LSeries.Linearity

/-! Exact historical supplier proof bodies from validation/dottie-score/dedekind-mixed-theta/DedekindCenteredPrimeArea.lean at 5b6d9753b0066817950a7831c6463d93bd90061a.
Only visibility, enclosing namespace and import scope are changed. The old centered
prime score, field degree bound, pole cancellation and log derivative statements
are retained. This source port avoids reimplementing the pole argument or pulling
in the unrelated hard-cell closure. -/
namespace FieldTarget.GaussianCenteredHistoric
open ArtinPrimitiveRootsConjecture Complex Filter Finset Set
open DedekindZetaZeroFree.AbelianQuotient (entire_division_at_zero)
open scoped Classical ComplexConjugate Topology
noncomputable section

theorem exists_entire_riemannZeta_sub_pole :
    ∃ A : ℂ → ℂ, Differentiable ℂ A ∧
      ∀ w ≠ 1, A w = riemannZeta w - (w - 1)⁻¹ := by
  let F (z : ℂ) := riemannZetaRegularized (z + 1) - 1
  have hF : Differentiable ℂ F :=
    (differentiable_riemannZetaRegularized.comp (differentiable_id.add_const 1)).sub_const 1
  have hF₀ : F 0 = 0 := by
    simp [F, riemannZetaRegularized, DirichletCharacter.LFunctionTrivChar₁]
  obtain ⟨U, hU, hEq⟩ := entire_division_at_zero F hF hF₀
  refine ⟨fun w ↦ U (w - 1), hU.comp (differentiable_id.sub_const 1), ?_⟩
  intro w hw
  have hne : w - 1 ≠ 0 := sub_ne_zero.mpr hw
  have hAt := hEq (w - 1)
  change riemannZetaRegularized ((w - 1) + 1) - 1 = (w - 1) * U (w - 1) at hAt
  rw [sub_add_cancel, riemannZetaRegularized_eq_mul hw] at hAt
  apply mul_left_cancel₀ hne
  rw [← hAt, mul_sub, mul_inv_cancel₀ hne]

variable (K : Type*) [Field K] [NumberField K]

/-- Each integer contributes one, and each rational prime subtracts the
norm-regrouped von Mangoldt coefficient of the field. -/
def centeredDedekindPrimeScore (n : ℕ) : ℝ :=
  1 - if n.Prime then numberFieldMangoldt K n else 0

abbrev fieldCoeff (n : ℕ) : ℂ := (numberFieldMangoldt K n : ℂ)

theorem fieldCoeff_le (p : ℕ) (hp : p.Prime) (k : ℕ) (hk : 2 ≤ k) :
    ‖fieldCoeff K (p ^ k)‖ ≤ (Module.finrank ℚ K : ℝ) * Real.log p := by
  have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
  have hmass : (residueDegreeMass K p k : ℝ) ≤ Module.finrank ℚ K := by
    exact_mod_cast residueDegreeMass_le_finrank K hp k
  rw [fieldCoeff, numberFieldMangoldt_primePower K hp (by omega), Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hlog)]
  exact mul_le_mul_of_nonneg_right hmass hlog

theorem centeredDedekindPrimeScore_cast :
    (fun n ↦ (centeredDedekindPrimeScore K n : ℂ)) =
      1 - RationalPrimePowers.primeCoefficients (fieldCoeff K) := by
  funext n
  by_cases hp : n.Prime <;>
    simp [centeredDedekindPrimeScore, RationalPrimePowers.primeCoefficients, hp]

theorem logDeriv_regularization_eq {Z R : ℂ → ℂ} (hZ : IsDedekindZeta K Z)
    (hR : ∀ w ≠ 1, R w = (w - 1) * Z w) {s : ℂ} (hs : 1 < s.re)
    (hK : NumberField.dedekindZeta K s ≠ 0) :
    logDeriv R s = (s - 1)⁻¹ + logDeriv (NumberField.dedekindZeta K) s := by
  have hs₁ : s ≠ 1 := by
    rintro rfl
    norm_num at hs
  have hA : {w : ℂ | 1 < w.re} ∈ 𝓝 s :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs
  have hEq : Z =ᶠ[𝓝 s] NumberField.dedekindZeta K := by
    filter_upwards [hA] with w hw using hZ.2 w hw
  have hKdiff : DifferentiableAt ℂ (NumberField.dedekindZeta K) s :=
    (hZ.1.differentiableAt (isOpen_compl_singleton.mem_nhds hs₁)).congr_of_eventuallyEq hEq.symm
  have hNear : R =ᶠ[𝓝 s] fun w ↦ (w - 1) * NumberField.dedekindZeta K w := by
    filter_upwards [hEq, isOpen_ne.mem_nhds hs₁] with w hEq' hw
    rw [hR w hw, hEq']
  have hsub : DifferentiableAt ℂ (fun w : ℂ ↦ w - 1) s := by fun_prop
  rw [(logDeriv_congr_nhds hNear).eq_of_nhds,
    logDeriv_fun_mul (f := fun w : ℂ ↦ w - 1) s (sub_ne_zero.mpr hs₁) hK hsub hKdiff]
  simp [logDeriv]


end
end FieldTarget.GaussianCenteredHistoric

#print axioms FieldTarget.GaussianCenteredHistoric.exists_entire_riemannZeta_sub_pole
#print axioms FieldTarget.GaussianCenteredHistoric.fieldCoeff_le
#print axioms FieldTarget.GaussianCenteredHistoric.centeredDedekindPrimeScore_cast
#print axioms FieldTarget.GaussianCenteredHistoric.logDeriv_regularization_eq
