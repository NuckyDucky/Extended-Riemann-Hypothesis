import FormalTargets.AbcInequalityFields
import FormalTargets.SkolemProblem

set_option autoImplicit false
noncomputable section
namespace FormalTargetResearch

/-- Independent recursive definitions are compared by induction, not by changing their constants. -/
theorem tower_eq_SkolemProblem : AbcInequalityFields.AbcStatement.tower = SkolemProblem.AbcStatement.tower := by
  funext h x
  induction h with
  | zero => rfl
  | succ h ih => simp only [AbcInequalityFields.AbcStatement.tower, SkolemProblem.AbcStatement.tower, ih]

#print axioms tower_eq_SkolemProblem

end FormalTargetResearch
