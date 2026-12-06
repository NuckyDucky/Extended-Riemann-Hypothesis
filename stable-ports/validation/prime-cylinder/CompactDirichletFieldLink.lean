import CompactDirichletFieldStatements
import ERH.StableCompactDirichlet

namespace Dirichlet435

theorem LFunction_eq_zero_re : DirichletLZerosOnLine :=
  ERH.StableCompactDirichlet.zeros_on_line

end Dirichlet435

namespace FieldTarget

theorem publishedDirichletOnFieldPin : DirichletLZerosOnLine := by
  intro N _ χ s lo hi hzero
  have hs : s ≠ 1 := by rintro rfl; simp at hi
  exact Dirichlet435.LFunction_eq_zero_re N χ s lo hi ((compactLFunction_eq_field_off_one χ hs).trans hzero)

#check @publishedDirichletOnFieldPin
#print axioms publishedDirichletOnFieldPin
#print axioms ERH.StableCompactDirichlet.nonvanishing_right
#print axioms ERH.StableCompactDirichlet.riemann_hypothesis

end FieldTarget
