import DedekindRelativeRampArea
import DedekindCuretonThorner
import TwoCutoffPrefixArea

/-! Apply the two-cutoff receiver to the relative Dedekind zeta quotient.
The window reads lower-field minus upper-field ideal von Mangoldt mass. -/

namespace FieldTarget

open ArtinPrimitiveRootsConjecture Complex NumberField RampPrimeWindow
open scoped ArithmeticFunction.vonMangoldt
open private zetaContinuation zetaContinuation_spec regularization regularization_spec
  regularization_one relativeFactor relativeRampFactor_analytic relativeRampFactor_hasSum
  dedekindZetaRH_of_relativeRampFactor_ne_zero_right from DedekindRelativeRampArea
open private commutator_fixedField_isAbelian from DedekindSolvableQuotient
open private relativeCoeff from DedekindRelativePrimeArea

noncomputable section

variable (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L]

def RelativeDedekindTwoCutoffArea : Prop :=
  CofinalTwoCutoffRampArea (relativeRampWeight K L)

theorem relativeTwoCutoffCoefficient_eq_mangoldt (n : ℕ) :
    Λ n * (-relativeRampWeight K L n) = numberFieldMangoldt K n - numberFieldMangoldt L n := by
  have h := congrArg Complex.re (relativeRamp_coefficients K L n)
  simp only [coefficients, relativeCoeff, ofReal_re, neg_re, sub_re] at h
  rw [mul_neg, h, neg_neg]

def RelativeDedekindPrefixUpperBound : Prop :=
  CofinalWindowPrefixUpperBound (fun n ↦ numberFieldMangoldt K n - numberFieldMangoldt L n)

theorem relativeDedekindTwoCutoffArea_of_prefix_upper_bound
    (hPrefix : RelativeDedekindPrefixUpperBound K L) : RelativeDedekindTwoCutoffArea K L := by
  apply cofinalTwoCutoffRampArea_of_window_prefix_upper_bound
  simpa only [RelativeDedekindPrefixUpperBound, relativeTwoCutoffCoefficient_eq_mangoldt]
    using hPrefix

private theorem relativeRampFactor_ne_zero_at_right_edge
    (hKne : ∀ s : ℂ, 1 / 2 < s.re → regularization K s ≠ 0)
    (s : ℂ) (hs : 1 ≤ s.re) : relativeFactor K L s ≠ 0 := by
  apply div_ne_zero _ (hKne s (by linarith))
  by_cases hs1 : s = 1
  · rw [hs1, regularization_one]
    exact_mod_cast dedekindZeta_residue_ne_zero L
  obtain ⟨W, hW, _, hFree⟩ := exists_dedekind_continuation_with_zero_control L
  have hZ : zetaContinuation L s ≠ 0 :=
    continuation_ne_zero_above (zetaContinuation_spec L).1 hW hFree (by linarith) hs1
  rw [(regularization_spec L).2 s hs1]
  exact mul_ne_zero (sub_ne_zero.mpr hs1) hZ

theorem dedekindZetaRH_of_relative_two_cutoff_area_of_base_regularized_ne_zero
    (hKne : ∀ s : ℂ, 1 / 2 < s.re → regularization K s ≠ 0)
    (hArea : RelativeDedekindTwoCutoffArea K L) : DedekindZetaRH L := by
  let H := relativeFactor K L
  have hH := relativeRampFactor_analytic K L hKne
  have hSeries := relativeRampFactor_hasSum K L hKne
  have hEdge := relativeRampFactor_ne_zero_at_right_edge K L hKne
  have hC := center_eq_of_hasSum (hH 1 (by norm_num)) (hEdge 1 (by norm_num)) hSeries
  apply dedekindZetaRH_of_relativeRampFactor_ne_zero_right K L
  intro w hlo hhi
  exact nonzero_right_of_cofinal_two_cutoff_areas
    (B := (Module.finrank ℚ L : ℝ) + (Module.finrank ℚ K : ℝ) + 1)
    (by positivity) (fun n ↦ (relativeRampWeight_bounded K L n).trans (by linarith))
    hH hEdge hC hSeries hArea hlo hhi

theorem dedekindZetaRH_of_dirichlet_and_nonabelian_relative_two_cutoff_areas
    (hD : ∀ (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m), StripZerosOnLine χ.LFunction)
    (hArea : ∀ (E : Type) [Field E] [NumberField E] [IsGalois ℚ E],
      ¬ IsAbelianGalois ℚ E →
      RelativeDedekindTwoCutoffArea (IntermediateField.fixedField (commutator (E ≃ₐ[ℚ] E))) E) :
    DedekindZetaRH K := by
  classical
  apply dedekindZetaRH_of_all_galois_over_rat _ K
  intro E _ _ _
  by_cases hab : IsAbelianGalois ℚ E
  · let : IsAbelianGalois ℚ E := hab
    exact dedekindZetaRH_of_dirichlet_of_abelian hD E
  · let F := IntermediateField.fixedField (commutator (E ≃ₐ[ℚ] E))
    let : IsAbelianGalois ℚ F := commutator_fixedField_isAbelian ℚ E
    exact dedekindZetaRH_of_relative_two_cutoff_area_of_base_regularized_ne_zero F E
      (fun s hs ↦ dedekind_regularization_ne_zero_of_dirichlet_of_abelian F hD
        (zetaContinuation_spec F).1 (regularization_spec F).1 (regularization_spec F).2 hs)
      (hArea E hab)

theorem dedekindZetaRH_of_dirichlet_and_nonabelian_relative_prefix_upper_bounds
    (hD : ∀ (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m), StripZerosOnLine χ.LFunction)
    (hPrefix : ∀ (E : Type) [Field E] [NumberField E] [IsGalois ℚ E],
      ¬ IsAbelianGalois ℚ E →
      RelativeDedekindPrefixUpperBound (IntermediateField.fixedField (commutator (E ≃ₐ[ℚ] E))) E) :
    DedekindZetaRH K := by
  apply dedekindZetaRH_of_dirichlet_and_nonabelian_relative_two_cutoff_areas K hD
  intro E _ _ _ hab
  exact relativeDedekindTwoCutoffArea_of_prefix_upper_bound _ _ (hPrefix E hab)

#print axioms relativeTwoCutoffCoefficient_eq_mangoldt
#print axioms relativeRampFactor_ne_zero_at_right_edge
#print axioms dedekindZetaRH_of_relative_two_cutoff_area_of_base_regularized_ne_zero
#check @dedekindZetaRH_of_dirichlet_and_nonabelian_relative_two_cutoff_areas
#print axioms dedekindZetaRH_of_dirichlet_and_nonabelian_relative_two_cutoff_areas
#check @dedekindZetaRH_of_dirichlet_and_nonabelian_relative_prefix_upper_bounds
#print axioms dedekindZetaRH_of_dirichlet_and_nonabelian_relative_prefix_upper_bounds

end
end FieldTarget
