import DedekindDiscriminant23EulerProduct

namespace FieldTarget

open scoped NumberField nonZeroDivisors

local notation "F23" => (discriminant23QuadraticSubfield : Type)

/-- The two norm-two primes have distinct values under the faithful class
character, so its ideal weight cannot factor through the absolute norm. -/
theorem discriminant23_classWeight_not_norm_composed (f : ℕ → ℂ) :
    ¬ ∀ I : Ideal (𝓞 F23), discriminant23ClassWeight 1 I = f I.absNorm := by
  classical
  intro h
  let P := discriminant23NormTwoIdeal
  let Q := discriminant23NormTwoConjugateIdeal
  have hP : P.absNorm = 2 := discriminant23NormTwoIdeal_absNorm
  have hQ : Q.absNorm = 2 := discriminant23NormTwoConjugateIdeal_absNorm
  have hP0 : P ≠ ⊥ := by intro he; simp [he] at hP
  have hQ0 : Q ≠ ⊥ := by intro he; simp [he] at hQ
  have he : discriminant23ClassWeight 1 P = discriminant23ClassWeight 1 Q := by
    rw [h P, h Q, hP, hQ]
  simp only [discriminant23ClassWeight, dite_eq_left hP0, dite_eq_left hQ0, pow_one] at he
  have hClass := discriminant23ClassCharacter_injective he
  change discriminant23NormTwoClass = ClassGroup.mk0 discriminant23NormTwoConjugateRepresentative
    at hClass
  rw [discriminant23_normTwoConjugate_class] at hClass
  exact discriminant23_normTwoClass_ne_inv hClass

#print axioms discriminant23_classWeight_not_norm_composed

end FieldTarget
