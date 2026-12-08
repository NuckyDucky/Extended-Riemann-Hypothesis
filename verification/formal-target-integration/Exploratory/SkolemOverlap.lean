import FormalTargets.SkolemProblem
import FormalTargets.SkolemPositivity

set_option autoImplicit false

namespace FormalTargetResearch

/-- Shared decision specification: the two modules use separately defined
recurrence step, characteristic polynomial and simple-list predicates. -/
theorem skolem_decision_overlap :
    SkolemProblem.Arithmetic.Roth.Subspace.positivityDecision ↔
      SkolemPositivity.Arithmetic.Roth.Positivity.positivitySimple := by
  rfl

/-- Transfer the exact simple-list decision clause to the full Skolem target's
corresponding constituent, without claiming the other six clauses. -/
theorem skolem_decision_of_positivity
    (h : SkolemPositivity.Statement) :
    SkolemProblem.Arithmetic.Roth.Subspace.positivityDecision := by
  exact skolem_decision_overlap.mpr h.2.2.2.2.2.2.2.2.1

#print axioms skolem_decision_overlap
#print axioms skolem_decision_of_positivity
end FormalTargetResearch
