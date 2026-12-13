import FormalTargets.AbcInequalityFields
import FormalTargets.SzpiroConjectureSharp

set_option autoImplicit false
noncomputable section
namespace FormalTargetResearch

/-- Independent recursive definitions are compared by induction, not by changing their constants. -/
theorem tower_eq_SzpiroConjectureSharp : AbcInequalityFields.AbcStatement.tower = SzpiroConjectureSharp.AbcStatement.tower := by
  funext h x
  induction h with
  | zero => rfl
  | succ h ih => simp only [AbcInequalityFields.AbcStatement.tower, SzpiroConjectureSharp.AbcStatement.tower, ih]

#print axioms tower_eq_SzpiroConjectureSharp

end FormalTargetResearch
