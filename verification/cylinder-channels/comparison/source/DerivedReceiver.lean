import CommutatorComparison
import NonidentityField
import GeneralReceiver

namespace FieldTarget.PrimePairs.DerivedReceiver

open ArtinPrimitiveRootsConjecture CommutatorComparison
open OAI.NumberTheory.ExtendedRiemannHypothesis

/-- One auxiliary prime per field. A sufficiently late cutoff is allowed
to depend on the element and on the parameters. -/
theorem field_of_test (K : IntermediateField ℚ ℂ) [NumberField K] [IsGalois ℚ K]
    (h : NoDerivedExcess K) : DedekindZetaRH K := by
  by_contra H
  obtain ⟨q, hq, cap⟩ := h
  obtain ⟨g, hg, hne, P, often⟩ := NonidentityField.excess_of_not_rh K H q hq
  exact often (cap g hg hne P)

/-- Transport the specified tower, including its primitive twelfth root and
its sextic embedding, to a subfield of the complex numbers. -/
theorem supplied_of_tower_tests
    (test : ∀ (K : IntermediateField ℚ ℂ) [NumberField K] [IsGalois ℚ K],
      (∃ ζ : K, IsPrimitiveRoot ζ 12) → (Discriminant23GaloisField →ₐ[ℚ] K) →
      NoDerivedExcess K) :
    _root_.ExtendedRiemannHypothesis.Statement := by
  apply NinthPass.supplied_erh_iff_all_field_rh.mpr
  intro k _ _
  apply allRH_of_twelfth_root_sextic_overfield_RH _ k
  intro L _ _ _ root incl
  let i : L →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let K : IntermediateField ℚ ℂ := i.fieldRange
  let e : L ≃ₐ[ℚ] K := AlgEquiv.ofBijective i.rangeRestrict
    ⟨RingHom.injective _, AlgHom.rangeRestrict_surjective i⟩
  let : FiniteDimensional ℚ K :=
    Module.Finite.of_surjective e.toLinearMap e.surjective
  let : NumberField K := NumberField.of_module_finite ℚ K
  let : IsGalois ℚ K := IsGalois.of_algEquiv e
  obtain ⟨ζ, hζ⟩ := root
  have rt : ∃ z : K, IsPrimitiveRoot z 12 := ⟨e ζ, hζ.map_of_injective e.injective⟩
  exact dedekindZetaRH_of_galois_embedding L K e.toAlgHom
    (field_of_test K (test K rt (e.toAlgHom.comp incl)))

/-- The analytic bridge uses the nonidentity selector, then the
two independent intermediate bounds on the same normalized gain. -/
theorem supplied_of_comparison (upper : ArithmeticBound) (lower : GainLowerBound) :
    _root_.ExtendedRiemannHypothesis.Statement :=
  supplied_of_tower_tests fun K _ _ _ _ => test_of_bounds K upper lower

end FieldTarget.PrimePairs.DerivedReceiver

#print axioms FieldTarget.PrimePairs.DerivedReceiver.field_of_test
#print axioms FieldTarget.PrimePairs.DerivedReceiver.supplied_of_tower_tests
#print axioms FieldTarget.PrimePairs.DerivedReceiver.supplied_of_comparison
