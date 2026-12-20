import FiniteGridERH
#check FieldTarget.FiniteGrid.supplied_erh
#print ExtendedRiemannHypothesis.Statement
#print NumberField.dedekindZeta
#print axioms FieldTarget.FiniteGrid.supplied_erh
#print axioms FieldTarget.Recovery.supplied_erh
#print axioms FieldTarget.Recovery.matrix_obstruction
example : ∀ (F : Type) [Field F] [NumberField F],
    ∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧
      (∀ s : ℂ, 1 < s.re → Z s = (s - 1) * NumberField.dedekindZeta F s) ∧
      (∀ s : ℂ, 0 < s.re → Z s = 0 → s.re = 1 / 2) :=
  FieldTarget.FiniteGrid.supplied_erh
