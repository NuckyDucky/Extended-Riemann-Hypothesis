import Height58IntegerTrace.Table

namespace FieldTarget

set_option exponentiation.threshold 1024
set_option maxRecDepth 16384
set_option maxHeartbeats 0

theorem height58_initial_phases_checked : ∀ i : Fin 24,
    height58ArchiveInitialPhase i = refinedPhaseSeedTriple (gauss24RefinedPair i).1 := by
  decide +kernel

theorem height58_phase_step_checked :
    height58ArchivedPhaseStep = refinedPhaseSeedTriple gauss24RefinedDenominator := by
  decide +kernel

theorem height58_archived_comparisons_checked (base : Bool) (k : Fin 48) :
    Height58RefinedIntegerCheck height58ArchiveCoefficient base k := by
  exact height58_degree_checks
    (P := fun degree ↦ ∀ t : Bool, Height58RefinedIntegerCheck height58ArchiveCoefficient t degree)
    (by
      intro q
      fin_cases q <;> decide +kernel) k base

#print axioms height58_initial_phases_checked
#print axioms height58_phase_step_checked
#print axioms height58_archived_comparisons_checked

end FieldTarget
