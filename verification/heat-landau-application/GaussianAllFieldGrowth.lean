import GaussianPrefixGrowth
import GaussianSuppliedERH

namespace FieldTarget
open ERH.ExternalResearch ArtinPrimitiveRootsConjecture Complex
noncomputable section

theorem allFieldGaussian_summable (K : Type) [Field K] [NumberField K] :
    LSeriesSummable (fun n => (allFieldGaussianCoeff K n:ℂ)) 2 := by
  obtain ⟨Z,hZ,_⟩ := exists_dedekind_continuation_with_reflection K
  obtain ⟨R,_,hR⟩ := exists_entire_dedekind_regularization hZ
  obtain ⟨A,_,hA⟩ := GaussianCenteredHistoric.exists_entire_riemannZeta_sub_pole
  exact (allFieldGaussian_hasSum K hZ hR hA (by norm_num : 1<(2:ℂ).re)).LSeriesSummable

theorem allFieldGaussian_area_of_dyadic (K : Type) [Field K] [NumberField K]
    (h : SquareRootDyadicUpper (allFieldGaussianCoeff K)) :
    AllFieldGaussianAreaBudget K := by
  apply gaussian_area_of_dyadic_upper (allFieldGaussianCoeff_zero K)
    (B := (Module.finrank ℚ K:ℝ)+1) _ (allFieldGaussian_summable K) h
  intro n
  simpa only [Complex.norm_real,Real.norm_eq_abs] using allFieldGaussianCoeff_bound K n

theorem supplied_erh_of_all_field_dyadic_growth
    (h : ∀ (K : Type) [Field K] [NumberField K],
      SquareRootDyadicUpper (allFieldGaussianCoeff K)) :
    ExtendedRiemannHypothesis.Statement :=
  supplied_erh_of_all_field_gaussian_areas (fun K _ _ => allFieldGaussian_area_of_dyadic K (h K))

end
end FieldTarget

#print axioms FieldTarget.allFieldGaussian_summable
#print axioms FieldTarget.allFieldGaussian_area_of_dyadic
#print axioms FieldTarget.supplied_erh_of_all_field_dyadic_growth
