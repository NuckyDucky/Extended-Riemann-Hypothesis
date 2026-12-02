import Statements
import DedekindSevenEighthsCoverage

namespace FieldTarget

theorem compactDirichlet_premise_eq :
    DirichletLZerosOnLine =
      (∀ (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m), StripZerosOnLine χ.LFunction) :=
  rfl

#check compactDirichlet_premise_eq
#print axioms compactDirichlet_premise_eq

end FieldTarget
