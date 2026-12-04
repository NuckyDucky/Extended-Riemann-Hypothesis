import Main

/-! The stable ERH adapter imports the full pinned source proof. -/
namespace ERH.StableCompactDirichlet

theorem zeros_on_line : DirichletLZerosOnLine :=
  _root_.LFunction_eq_zero_re

theorem nonvanishing_right : DirichletLNonvanishingRightOfHalf :=
  _root_.LFunction_ne_zero_of_half_lt_re

theorem riemann_hypothesis : RiemannHypothesis :=
  _root_.riemannHypothesis

#print axioms zeros_on_line
#print axioms nonvanishing_right
#print axioms riemann_hypothesis

end ERH.StableCompactDirichlet
