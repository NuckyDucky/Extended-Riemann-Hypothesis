import FormalTargets.AbcInequalityFields
import FormalTargets.VojtaConjecture

set_option autoImplicit false
noncomputable section
namespace FormalTargetResearch

/-- Independent recursive definitions are compared by induction, not by changing their constants. -/
theorem tower_eq_VojtaConjecture : AbcInequalityFields.AbcStatement.tower = VojtaConjecture.AbcStatement.tower := by
  funext h x
  induction h with
  | zero => rfl
  | succ h ih => simp only [AbcInequalityFields.AbcStatement.tower, VojtaConjecture.AbcStatement.tower, ih]

#print axioms tower_eq_VojtaConjecture

end FormalTargetResearch
