import SignedPrimePairArea
import TenthPassERHLinked

/-! The relative pair estimate implies the exact pole-removed target.
Conversely, failure forces one fixed field with a surviving zero and a
positive signed distinct-pair excess on every sufficiently late window. -/

namespace FieldTarget.PrimePairs

open ArtinPrimitiveRootsConjecture DyadicPrimeWindow
open private commutator_fixedField_isAbelian from DedekindSolvableQuotient

noncomputable section

abbrev base (L : Type) [Field L] [NumberField L] :=
  IntermediateField.fixedField (commutator (L ≃ₐ[ℚ] L))

def RestrictedPairs : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
    (∃ ζ : L, IsPrimitiveRoot ζ 12) → (Discriminant23GaloisField →ₐ[ℚ] L) →
    PairBudget (weight (base L) L)

theorem field_of_pairs (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    (h : PairBudget (weight (base L) L)) : DedekindZetaRH L := by
  let F := base L
  let : IsAbelianGalois ℚ F := commutator_fixedField_isAbelian ℚ L
  exact dedekindZetaRH_of_dirichlet_and_galois_commutator_prime_area L
    (compactDirichlet_premise_eq ▸ publishedDirichletOnFieldPin)
    ((relativeDedekindPrimeArea_iff_splitDifference F L).mpr
      ((cofinalRelativeNonsplitArea_iff_splitDifference F L).mp
        (relative_area_of_pairs F L h)))

theorem supplied_erh_of_pairs (h : RestrictedPairs) :
    ExtendedRiemannHypothesis.Statement := by
  apply TenthPassJoint.supplied_erh_of_relative_area
  intro L _ _ _ root inc
  let F := base L
  let : IsAbelianGalois ℚ F := commutator_fixedField_isAbelian ℚ L
  exact relative_area_of_pairs F L (h L root inc)

/-- Each field can use whichever of the independent conclusions is available. -/
theorem supplied_erh_of_pairs_or_cover
    (h : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      (∃ ζ : L, IsPrimitiveRoot ζ 12) → (Discriminant23GaloisField →ₐ[ℚ] L) →
      PairBudget (weight (base L) L) ∨ HasDottieCompletedWeightedSamplesToSevenEighths L) :
    ExtendedRiemannHypothesis.Statement := by
  apply NinthPass.supplied_erh_iff_all_field_rh.mpr
  suffices H : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      (∃ ζ : L, IsPrimitiveRoot ζ 12) → (Discriminant23GaloisField →ₐ[ℚ] L) → DedekindZetaRH L from
    fun K _ _ => allRH_of_twelfth_root_sextic_overfield_RH H K
  intro L _ _ _ root inc
  rcases h L root inc with hp | hc
  · exact field_of_pairs L hp
  · exact (EighthPass.dedekindZetaRH_iff_completed_weighted_samples_to_seven_eighths L).mpr hc

theorem failure_forces_pairs (h : ¬ ExtendedRiemannHypothesis.Statement) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L),
      (∃ ζ : L, IsPrimitiveRoot ζ 12) ∧ Nonempty (Discriminant23GaloisField →ₐ[ℚ] L) ∧
      (∃ w : ℂ, 1/2 < w.re ∧ w.re ≤ 7/8 ∧ 0 ≤ w.im ∧ mixedThetaContinuation L w = 0) ∧
      ∃ κ : ℝ, 0 < κ ∧ κ < 1/2 ∧ ∀ δ > (0:ℝ), ∃ t : ℝ, ∀ U ≥ t,
        Real.exp (κ*U) < pairIntegral (weight (base L) L) U ((1+δ)*U) := by
  have bad : ¬ ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      (∃ ζ : L, IsPrimitiveRoot ζ 12) → (Discriminant23GaloisField →ₐ[ℚ] L) → DedekindZetaRH L :=
    fun HH => h (NinthPass.supplied_erh_iff_all_field_rh.mpr
      fun K _ _ => allRH_of_twelfth_root_sextic_overfield_RH HH K)
  push Not at bad
  obtain ⟨L,fl,nf,gal,root,inc,hbad⟩ := bad
  have hz := mt (EighthPass.dedekindZetaRH_iff_seven_eighths_nonnegative_band L).mpr hbad
  have hp := mt (field_of_pairs L) hbad
  unfold PairBudget at hp
  push Not at hz hp
  exact ⟨L,fl,nf,gal,root,⟨inc⟩,hz,hp⟩

end
end FieldTarget.PrimePairs

#print axioms FieldTarget.PrimePairs.field_of_pairs
#print axioms FieldTarget.PrimePairs.supplied_erh_of_pairs
#print axioms FieldTarget.PrimePairs.supplied_erh_of_pairs_or_cover
#print axioms FieldTarget.PrimePairs.failure_forces_pairs
