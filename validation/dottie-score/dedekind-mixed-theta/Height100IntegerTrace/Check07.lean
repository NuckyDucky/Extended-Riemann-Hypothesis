import Height100IntegerTrace.Table

namespace FieldTarget

set_option exponentiation.threshold 1024
set_option maxRecDepth 16384
set_option maxHeartbeats 0

theorem height100_archive_trace_28 (j : Fin 2) :
    ∀ i : Fin 96, Height100PanelTraceAgrees height100ArchivedInitialPhase height100ArchivedPhaseStep
      height100ArchivedTrace (height100PanelIndex 28 j) i := by
  intro i
  exact height100_node_checks
    (F := fun n ↦ Height100PanelTraceAgrees height100ArchivedInitialPhase height100ArchivedPhaseStep
      height100ArchivedTrace (height100PanelIndex 28 j) n) (by
        intro q
        fin_cases j <;> fin_cases q <;> decide +kernel) i

theorem height100_archive_block_28 (base : Bool) (k : Fin 64) :
    height100ArchivedBlock 28 base k = height100RoundedBlock height100ArchivedTrace base 28 k := by
  exact height100_degree_checks
    (F := fun degree ↦ ∀ t : Bool, height100ArchivedBlock 28 t degree =
      height100RoundedBlock height100ArchivedTrace t 28 degree) (by
        intro q
        fin_cases q <;> decide +kernel) k base

#print axioms height100_archive_trace_28
#print axioms height100_archive_block_28

theorem height100_archive_trace_29 (j : Fin 2) :
    ∀ i : Fin 96, Height100PanelTraceAgrees height100ArchivedInitialPhase height100ArchivedPhaseStep
      height100ArchivedTrace (height100PanelIndex 29 j) i := by
  intro i
  exact height100_node_checks
    (F := fun n ↦ Height100PanelTraceAgrees height100ArchivedInitialPhase height100ArchivedPhaseStep
      height100ArchivedTrace (height100PanelIndex 29 j) n) (by
        intro q
        fin_cases j <;> fin_cases q <;> decide +kernel) i

theorem height100_archive_block_29 (base : Bool) (k : Fin 64) :
    height100ArchivedBlock 29 base k = height100RoundedBlock height100ArchivedTrace base 29 k := by
  exact height100_degree_checks
    (F := fun degree ↦ ∀ t : Bool, height100ArchivedBlock 29 t degree =
      height100RoundedBlock height100ArchivedTrace t 29 degree) (by
        intro q
        fin_cases q <;> decide +kernel) k base

#print axioms height100_archive_trace_29
#print axioms height100_archive_block_29

theorem height100_archive_trace_30 (j : Fin 2) :
    ∀ i : Fin 96, Height100PanelTraceAgrees height100ArchivedInitialPhase height100ArchivedPhaseStep
      height100ArchivedTrace (height100PanelIndex 30 j) i := by
  intro i
  exact height100_node_checks
    (F := fun n ↦ Height100PanelTraceAgrees height100ArchivedInitialPhase height100ArchivedPhaseStep
      height100ArchivedTrace (height100PanelIndex 30 j) n) (by
        intro q
        fin_cases j <;> fin_cases q <;> decide +kernel) i

theorem height100_archive_block_30 (base : Bool) (k : Fin 64) :
    height100ArchivedBlock 30 base k = height100RoundedBlock height100ArchivedTrace base 30 k := by
  exact height100_degree_checks
    (F := fun degree ↦ ∀ t : Bool, height100ArchivedBlock 30 t degree =
      height100RoundedBlock height100ArchivedTrace t 30 degree) (by
        intro q
        fin_cases q <;> decide +kernel) k base

#print axioms height100_archive_trace_30
#print axioms height100_archive_block_30

theorem height100_archive_trace_31 (j : Fin 2) :
    ∀ i : Fin 96, Height100PanelTraceAgrees height100ArchivedInitialPhase height100ArchivedPhaseStep
      height100ArchivedTrace (height100PanelIndex 31 j) i := by
  intro i
  exact height100_node_checks
    (F := fun n ↦ Height100PanelTraceAgrees height100ArchivedInitialPhase height100ArchivedPhaseStep
      height100ArchivedTrace (height100PanelIndex 31 j) n) (by
        intro q
        fin_cases j <;> fin_cases q <;> decide +kernel) i

theorem height100_archive_block_31 (base : Bool) (k : Fin 64) :
    height100ArchivedBlock 31 base k = height100RoundedBlock height100ArchivedTrace base 31 k := by
  exact height100_degree_checks
    (F := fun degree ↦ ∀ t : Bool, height100ArchivedBlock 31 t degree =
      height100RoundedBlock height100ArchivedTrace t 31 degree) (by
        intro q
        fin_cases q <;> decide +kernel) k base

#print axioms height100_archive_trace_31
#print axioms height100_archive_block_31

end FieldTarget
