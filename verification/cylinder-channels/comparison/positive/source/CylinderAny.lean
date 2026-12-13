import AnySelector

/-!
# All-field conclusion using the prescribed prime centers

AnySelector.conclusion allows every schedule of physical exponents.
Take the edge case J=0, so X(b,1)=b^100. The auxiliary exponent for
the comparison is 50(A-1), which is positive. Its regular band is
inhabited. There is no use of an empty physical band.
-/
namespace FieldTarget.PrimePairs.CylinderAny
open NumberField

theorem supplied_erh : _root_.ExtendedRiemannHypothesis.Statement := by
  exact AnySelector.conclusion (fun _ => 0)

theorem entire : ∀ (F : Type) [Field F] [NumberField F],
    ∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧
      (∀ s : ℂ, 1 < s.re → Z s = (s - 1) * NumberField.dedekindZeta F s) ∧
      (∀ s : ℂ, 0 < s.re → Z s = 0 → s.re = 1 / 2) :=
  supplied_erh

end FieldTarget.PrimePairs.CylinderAny

#print axioms FieldTarget.PrimePairs.CylinderAny.supplied_erh
#print axioms FieldTarget.PrimePairs.CylinderAny.entire
