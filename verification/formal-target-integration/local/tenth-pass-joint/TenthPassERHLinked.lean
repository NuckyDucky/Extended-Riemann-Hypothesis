import TenthPassGreenLinked
import FieldResults
import ERHAssemblyLinked

/-! Integrate the actual prime-cylinder and weighted consumers with the exact
supplied ERH statement. The unproved arithmetic/analytic premises are explicit. -/
namespace FieldTarget.TenthPassJoint
open ArtinPrimitiveRootsConjecture PrimeHorn DyadicPrimeWindow
open FieldTarget.CylinderWindows

theorem supplied_erh_of_field_dyadic_cylinders
    (h : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      (∃ z : L, IsPrimitiveRoot z 12) → (Discriminant23GaloisField →ₐ[ℚ] L) →
      DyadicBudget (fieldGreenRankArea L)) : ExtendedRiemannHypothesis.Statement :=
  NinthPass.supplied_erh_iff_all_field_rh.mpr
    (fun K _ _ => allRH_of_field_dyadic_cylinders h K)

theorem supplied_erh_of_relative_area
    (area : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      (∃ ζ : L, IsPrimitiveRoot ζ 12) → (Discriminant23GaloisField →ₐ[ℚ] L) →
        CofinalPositiveCellArea (relativeNonsplitPrimeCellScore
          (IntermediateField.fixedField (commutator (L ≃ₐ[ℚ] L))) L)) :
    ExtendedRiemannHypothesis.Statement :=
  NinthPass.supplied_erh_iff_all_field_rh.mpr
    (fun K _ _ => allRH_of_twelfth_root_sextic_relative_area area K)

theorem supplied_erh_iff_nonabelian_weighted_cover :
    ExtendedRiemannHypothesis.Statement ↔
      ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
        ¬ IsAbelianGalois ℚ L → HasDottieCompletedWeightedSamplesToSevenEighths L := by
  constructor
  · intro h L _ _ _ _
    exact (EighthPass.dedekindZetaRH_iff_completed_weighted_samples_to_seven_eighths L).mp
      (NinthPass.supplied_erh_iff_all_field_rh.mp h L)
  · intro h
    exact NinthPass.supplied_erh_iff_all_field_rh.mpr
      (fun K _ _ => EighthPass.all_fields_of_nonabelian_weighted_cover h K)

theorem character_tail_of_pair_budget (P : PlaceChoices) (h : Results.CofinalPairBudget) :
    ∀ w : ℂ, 1 / 2 < w.re → w.re ≤ 7 / 8 → 31 < w.im →
      discriminant23CharacterFold w ≠ 0 :=
  EighthPass.sexticRH_iff_character_tail.mp (Results.sexticRH_of_pair_budget P h)

#check @supplied_erh_of_field_dyadic_cylinders
#check @supplied_erh_of_relative_area
#check @supplied_erh_iff_nonabelian_weighted_cover
#check @character_tail_of_pair_budget
#print axioms supplied_erh_of_field_dyadic_cylinders
#print axioms supplied_erh_of_relative_area
#print axioms supplied_erh_iff_nonabelian_weighted_cover
#print axioms character_tail_of_pair_budget
end FieldTarget.TenthPassJoint
