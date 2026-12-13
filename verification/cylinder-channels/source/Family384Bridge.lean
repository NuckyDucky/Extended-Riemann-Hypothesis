import TertiaryCounts

/- The two type definitions below are copied from the family 384 solution
OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean, namespace ERH.
Copyright 2026 The Formal Conjectures Authors. Apache 2.0, modified namespace.
https://www.apache.org/licenses/LICENSE-2.0
The assumption on the last theorem is explicit. No challenge stub is imported. -/
namespace Family384Bridge

def IsDedekindZeta (K : Type*) [Field K] [NumberField K] (Z : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ Z {1}ᶜ ∧ ∀ s : ℂ, 1 < s.re → Z s = NumberField.dedekindZeta K s


def ExtendedRiemannHypothesis (K : Type*) [Field K] [NumberField K] : Prop :=
  ∀ Z : ℂ → ℂ, IsDedekindZeta K Z → ∀ s : ℂ, 0 < s.re → s.re < 1 → Z s = 0 → s.re = 1 / 2

theorem same_field (F : Type) [Field F] [NumberField F] :
    ExtendedRiemannHypothesis F ↔ ArtinPrimitiveRootsConjecture.DedekindZetaRH F := Iff.rfl

theorem same_target :
    _root_.ExtendedRiemannHypothesis.Statement ↔
      ∀ (F : Type) [Field F] [NumberField F], ExtendedRiemannHypothesis F :=
  FieldTarget.NinthPass.supplied_erh_iff_all_field_rh

theorem from_family384
    (verified : ∀ (F : Type) [Field F] [NumberField F], ExtendedRiemannHypothesis F) :
    _root_.ExtendedRiemannHypothesis.Statement :=
  same_target.mpr verified

/-- The relative class weight is a difference of normalized class weights.
For degree 24 the turn class has two elements, the identity one. -/
theorem relative_class_sum (turnMass identityMass : ℝ) :
    8 * turnMass - 16 * identityMass = 16 * (turnMass / 2 - identityMass) := by ring

end Family384Bridge

#print axioms Family384Bridge.same_field
#print axioms Family384Bridge.same_target
#print axioms Family384Bridge.from_family384
#print axioms Family384Bridge.relative_class_sum
