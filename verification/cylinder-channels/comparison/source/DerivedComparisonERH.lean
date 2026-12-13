import DerivedReceiver
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Theorem
import OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.UnboundedGain

/-!
# ERH via the nonidentity commutator test

This assembly uses OpenAI's arithmetic and geometric intermediate theorems,
the rational Dirichlet zero theorem behind the abelian input and the project's
tower descent. The individual zero selector and the project statement are
connected by DerivedReceiver.
-/

namespace FieldTarget.PrimePairs.DerivedComparisonERH

open ArtinPrimitiveRootsConjecture CommutatorComparison DerivedReceiver
open OAI.NumberTheory.ExtendedRiemannHypothesis

/-- A test using only the nonidentity elements of the derived subgroup. -/
theorem derived_test (K : IntermediateField ℚ ℂ) [NumberField K] [IsGalois ℚ K] :
    NoDerivedExcess K :=
  test_of_bounds K arithmeticBound gainLowerBound

/-- The exact proposition supplied to the project. -/
theorem supplied_erh : _root_.ExtendedRiemannHypothesis.Statement :=
  supplied_of_tower_tests fun K _ _ _ _ => derived_test K

/-- Return to the project's continuation-independent predicate. -/
theorem field_rh (K : Type) [Field K] [NumberField K] : DedekindZetaRH K :=
  NinthPass.supplied_erh_iff_all_field_rh.mp supplied_erh K

end FieldTarget.PrimePairs.DerivedComparisonERH

#print axioms FieldTarget.PrimePairs.DerivedComparisonERH.derived_test
#print axioms FieldTarget.PrimePairs.DerivedComparisonERH.supplied_erh
#print axioms FieldTarget.PrimePairs.DerivedComparisonERH.field_rh
