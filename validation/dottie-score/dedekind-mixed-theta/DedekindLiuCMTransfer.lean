import DedekindPoleRemovedDottie
import DedekindZetaRegularization
import DedekindPositivePrimeArea

/-! Baiying Liu's Dedekind zeta statements use a continuation off the pole.
The Dottie coverage reduction asks for the entire, pole-removed reading.
These lemmas transfer that statement shape at the same complex input. -/

namespace FieldTarget

open ArtinPrimitiveRootsConjecture NumberField

/-- The statement in Liu's `src/Statements.lean`, using the local predicate
for a Dedekind zeta continuation. -/
abbrev DedekindContinuationZerosOnLine (K : Type) [Field K] [NumberField K] : Prop :=
  ∃ Z : ℂ → ℂ, IsDedekindZeta K Z ∧
    ∀ w : ℂ, 0 < w.re → w ≠ 1 → Z w = 0 → w.re = 1 / 2

/-- The continuation and zero conclusion of Liu's statement suffice
to supply the exact pole-removed strip input used by the Dottie theorem. -/
theorem exists_poleRemoved_nonzero_of_continuation_zerosOnLine
    (K : Type) [Field K] [NumberField K]
    (h : DedekindContinuationZerosOnLine K) :
    ∃ F : ℂ → ℂ, IsPoleRemovedDedekindZeta K F ∧
      ∀ w : ℂ, 1 / 2 < w.re → w.re < 1 → F w ≠ 0 := by
  obtain ⟨Z, hZ, hLine⟩ := h
  obtain ⟨F, hDiff, hEq⟩ := exists_entire_dedekind_regularization hZ
  refine ⟨F, ⟨hDiff, ?_⟩, ?_⟩
  · intro w hw
    have h1 : w ≠ 1 := by
      rintro rfl
      norm_num at hw
    rw [hEq w h1, hZ.2 w hw]
  · intro w hlo hhi
    have h1 : w ≠ 1 := by
      rintro rfl
      norm_num at hhi
    rw [hEq w h1]
    exact mul_ne_zero (sub_ne_zero.mpr h1)
      (fun hz ↦ (ne_of_gt hlo) (hLine w (by linarith) h1 hz))

/-- For the Liu-shaped CM premise, the remaining disk coverage needed for
all-field Dedekind RH is precisely the existing non-CM Galois coverage. -/
theorem allDedekindRH_iff_nonCM_weighted_samples_of_cm_zerosOnLine
    (hCM : ∀ (K : Type) [Field K] [NumberField K] [IsCMField K],
      DedekindContinuationZerosOnLine K) :
    (∀ (K : Type) [Field K] [NumberField K], DedekindZetaRH K) ↔
      ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
        (∃ ζ : L, IsPrimitiveRoot ζ 12) → ¬ IsCMField L →
          HasDottieCompletedWeightedSamplesToSevenEighths L :=
  allDedekindRH_iff_twelfthRoot_nonCM_weighted_samples
    (fun K _ _ _ ↦ exists_poleRemoved_nonzero_of_continuation_zerosOnLine K (hCM K))

/-- The CM theorem leaves the cofinal prime-area estimate only for non-CM
Galois fields containing a primitive twelfth root of unity. -/
theorem dedekindZetaRH_of_cm_zerosOnLine_and_nonCM_primeArea
    (hCM : ∀ (K : Type) [Field K] [NumberField K] [IsCMField K],
      DedekindContinuationZerosOnLine K)
    (hRH : RiemannHypothesis)
    (hArea : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      (∃ ζ : L, IsPrimitiveRoot ζ 12) → ¬ IsCMField L → DedekindCofinalPositiveArea L)
    (K : Type*) [Field K] [NumberField K] : DedekindZetaRH K := by
  apply dedekindZetaRH_of_galois_twelfthRoot_fields _ K
  intro L _ _ _ hRoot
  by_cases hc : IsCMField L
  · let : IsCMField L := hc
    obtain ⟨Z, hZ, hLine⟩ := hCM L
    apply (dedekindZetaRH_iff_strip hZ).mpr
    intro w hlo hhi hZero
    have hw₁ : w ≠ 1 := by
      rintro rfl
      norm_num at hhi
    exact hLine w hlo hw₁ hZero
  · exact dedekindZetaRH_of_cofinal_positive_area L hRH (hArea L hRoot hc)

#print axioms exists_poleRemoved_nonzero_of_continuation_zerosOnLine
#print axioms allDedekindRH_iff_nonCM_weighted_samples_of_cm_zerosOnLine
#print axioms dedekindZetaRH_of_cm_zerosOnLine_and_nonCM_primeArea

end FieldTarget
