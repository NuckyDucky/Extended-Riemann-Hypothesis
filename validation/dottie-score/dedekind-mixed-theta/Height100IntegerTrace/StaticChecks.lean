import Height100IntegerTrace.Table

namespace FieldTarget

set_option maxRecDepth 16384
set_option maxHeartbeats 0

theorem height100_archive_initial_phases :
    ∀ i : Fin 96, height100ArchivedInitialPhase i = height100PhaseSeedTriple (chebyshev96Row i).1 := by
  intro i
  exact height100_node_checks
    (F := fun n ↦ height100ArchivedInitialPhase n = height100PhaseSeedTriple (chebyshev96Row n).1)
    (by intro q; fin_cases q <;> decide +kernel) i

theorem height100_archive_phase_step :
    height100ArchivedPhaseStep = height100PhaseSeedTriple (chebyshev96NodeDenominator : ℤ) := by
  decide +kernel

theorem height100_archived_comparisons_checked (base : Bool) (k : Fin 64) :
    Height100IntegerComparison height100ArchivedBlock base k := by
  exact height100_degree_checks
    (F := fun degree ↦ ∀ t : Bool, Height100IntegerComparison height100ArchivedBlock t degree) (by
      intro q
      fin_cases q <;> decide +kernel) k base

#print axioms height100_archive_initial_phases
#print axioms height100_archive_phase_step
#print axioms height100_archived_comparisons_checked

end FieldTarget
