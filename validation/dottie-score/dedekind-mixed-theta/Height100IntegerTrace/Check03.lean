import Height100IntegerTrace.Table

namespace FieldTarget

set_option exponentiation.threshold 1024
set_option maxRecDepth 16384
set_option maxHeartbeats 0

theorem height100_archive_trace_12 (j : Fin 2) :
    ∀ i : Fin 96, Height100PanelTraceAgrees height100ArchivedInitialPhase height100ArchivedPhaseStep
      height100ArchivedTrace (height100PanelIndex 12 j) i := by
  intro i
  exact height100_node_checks
    (F := fun n ↦ Height100PanelTraceAgrees height100ArchivedInitialPhase height100ArchivedPhaseStep
      height100ArchivedTrace (height100PanelIndex 12 j) n) (by
        intro q
        fin_cases j <;> fin_cases q <;> decide +kernel) i

theorem height100_archive_block_12 (base : Bool) (k : Fin 64) :
    height100ArchivedBlock 12 base k = height100RoundedBlock height100ArchivedTrace base 12 k := by
  exact height100_degree_checks
    (F := fun degree ↦ ∀ t : Bool, height100ArchivedBlock 12 t degree =
      height100RoundedBlock height100ArchivedTrace t 12 degree) (by
        intro q
        fin_cases q <;> decide +kernel) k base

#print axioms height100_archive_trace_12
#print axioms height100_archive_block_12

theorem height100_archive_trace_13 (j : Fin 2) :
    ∀ i : Fin 96, Height100PanelTraceAgrees height100ArchivedInitialPhase height100ArchivedPhaseStep
      height100ArchivedTrace (height100PanelIndex 13 j) i := by
  intro i
  exact height100_node_checks
    (F := fun n ↦ Height100PanelTraceAgrees height100ArchivedInitialPhase height100ArchivedPhaseStep
      height100ArchivedTrace (height100PanelIndex 13 j) n) (by
        intro q
        fin_cases j <;> fin_cases q <;> decide +kernel) i

theorem height100_archive_block_13 (base : Bool) (k : Fin 64) :
    height100ArchivedBlock 13 base k = height100RoundedBlock height100ArchivedTrace base 13 k := by
  exact height100_degree_checks
    (F := fun degree ↦ ∀ t : Bool, height100ArchivedBlock 13 t degree =
      height100RoundedBlock height100ArchivedTrace t 13 degree) (by
        intro q
        fin_cases q <;> decide +kernel) k base

#print axioms height100_archive_trace_13
#print axioms height100_archive_block_13

theorem height100_archive_trace_14 (j : Fin 2) :
    ∀ i : Fin 96, Height100PanelTraceAgrees height100ArchivedInitialPhase height100ArchivedPhaseStep
      height100ArchivedTrace (height100PanelIndex 14 j) i := by
  intro i
  exact height100_node_checks
    (F := fun n ↦ Height100PanelTraceAgrees height100ArchivedInitialPhase height100ArchivedPhaseStep
      height100ArchivedTrace (height100PanelIndex 14 j) n) (by
        intro q
        fin_cases j <;> fin_cases q <;> decide +kernel) i

theorem height100_archive_block_14 (base : Bool) (k : Fin 64) :
    height100ArchivedBlock 14 base k = height100RoundedBlock height100ArchivedTrace base 14 k := by
  exact height100_degree_checks
    (F := fun degree ↦ ∀ t : Bool, height100ArchivedBlock 14 t degree =
      height100RoundedBlock height100ArchivedTrace t 14 degree) (by
        intro q
        fin_cases q <;> decide +kernel) k base

#print axioms height100_archive_trace_14
#print axioms height100_archive_block_14

theorem height100_archive_trace_15 (j : Fin 2) :
    ∀ i : Fin 96, Height100PanelTraceAgrees height100ArchivedInitialPhase height100ArchivedPhaseStep
      height100ArchivedTrace (height100PanelIndex 15 j) i := by
  intro i
  exact height100_node_checks
    (F := fun n ↦ Height100PanelTraceAgrees height100ArchivedInitialPhase height100ArchivedPhaseStep
      height100ArchivedTrace (height100PanelIndex 15 j) n) (by
        intro q
        fin_cases j <;> fin_cases q <;> decide +kernel) i

theorem height100_archive_block_15 (base : Bool) (k : Fin 64) :
    height100ArchivedBlock 15 base k = height100RoundedBlock height100ArchivedTrace base 15 k := by
  exact height100_degree_checks
    (F := fun degree ↦ ∀ t : Bool, height100ArchivedBlock 15 t degree =
      height100RoundedBlock height100ArchivedTrace t 15 degree) (by
        intro q
        fin_cases q <;> decide +kernel) k base

#print axioms height100_archive_trace_15
#print axioms height100_archive_block_15

end FieldTarget
