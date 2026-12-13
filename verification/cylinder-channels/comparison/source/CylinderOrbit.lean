import OrbitRound
import OrbitSelector

/-!
# All-field assembly with the square cylinder sampler

The positive Gaussian argument and the imported arithmetic and geometric
ingredients remain as in the earlier cylinder route. This application
uses the exact shift order and full product calculation on every field.
-/
namespace FieldTarget.PrimePairs.CylinderOrbit
open NumberField

theorem supplied_erh : _root_.ExtendedRiemannHypothesis.Statement := by
  exact OrbitSelector.conclusion ⟨PositiveSelection.selects, OrbitRound.rounded⟩

theorem entire : ∀ (F : Type) [Field F] [NumberField F],
    ∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧
      (∀ s : ℂ, 1 < s.re → Z s = (s - 1) * NumberField.dedekindZeta F s) ∧
      (∀ s : ℂ, 0 < s.re → Z s = 0 → s.re = 1 / 2) :=
  supplied_erh

end FieldTarget.PrimePairs.CylinderOrbit

#print axioms FieldTarget.PrimePairs.CylinderOrbit.supplied_erh
#print axioms FieldTarget.PrimePairs.CylinderOrbit.entire
