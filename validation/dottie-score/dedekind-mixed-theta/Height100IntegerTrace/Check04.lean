import Height100IntegerTrace.Table

namespace FieldTarget

set_option exponentiation.threshold 1024
set_option maxRecDepth 16384
set_option maxHeartbeats 0

theorem height100_archive_trace_16 (j : Fin 2) :
    ∀ i : Fin 96, Height100PanelTraceAgrees height100ArchivedInitialPhase height100ArchivedPhaseStep
      height100ArchivedTrace (height100PanelIndex 16 j) i := by
  intro i
  exact height100_node_checks
    (F := fun n ↦ Height100PanelTraceAgrees height100ArchivedInitialPhase height100ArchivedPhaseStep
      height100ArchivedTrace (height100PanelIndex 16 j) n) (by
        intro q
        fin_cases j <;> fin_cases q <;> decide +kernel) i

theorem height100_archive_block_16 (base : Bool) (k : Fin 64) :
    height100ArchivedBlock 16 base k = height100RoundedBlock height100ArchivedTrace base 16 k := by
  exact height100_degree_checks
    (F := fun degree ↦ ∀ t : Bool, height100ArchivedBlock 16 t degree =
      height100RoundedBlock height100ArchivedTrace t 16 degree) (by
        intro q
        fin_cases q <;> decide +kernel) k base

#print axioms height100_archive_trace_16
#print axioms height100_archive_block_16

theorem height100_archive_trace_17 (j : Fin 2) :
    ∀ i : Fin 96, Height100PanelTraceAgrees height100ArchivedInitialPhase height100ArchivedPhaseStep
      height100ArchivedTrace (height100PanelIndex 17 j) i := by
  intro i
  exact height100_node_checks
    (F := fun n ↦ Height100PanelTraceAgrees height100ArchivedInitialPhase height100ArchivedPhaseStep
      height100ArchivedTrace (height100PanelIndex 17 j) n) (by
        intro q
        fin_cases j <;> fin_cases q <;> decide +kernel) i

theorem height100_archive_block_17 (base : Bool) (k : Fin 64) :
    height100ArchivedBlock 17 base k = height100RoundedBlock height100ArchivedTrace base 17 k := by
  exact height100_degree_checks
    (F := fun degree ↦ ∀ t : Bool, height100ArchivedBlock 17 t degree =
      height100RoundedBlock height100ArchivedTrace t 17 degree) (by
        intro q
        fin_cases q <;> decide +kernel) k base

#print axioms height100_archive_trace_17
#print axioms height100_archive_block_17

theorem height100_archive_trace_18 (j : Fin 2) :
    ∀ i : Fin 96, Height100PanelTraceAgrees height100ArchivedInitialPhase height100ArchivedPhaseStep
      height100ArchivedTrace (height100PanelIndex 18 j) i := by
  intro i
  exact height100_node_checks
    (F := fun n ↦ Height100PanelTraceAgrees height100ArchivedInitialPhase height100ArchivedPhaseStep
      height100ArchivedTrace (height100PanelIndex 18 j) n) (by
        intro q
        fin_cases j <;> fin_cases q <;> decide +kernel) i

theorem height100_archive_block_18 (base : Bool) (k : Fin 64) :
    height100ArchivedBlock 18 base k = height100RoundedBlock height100ArchivedTrace base 18 k := by
  exact height100_degree_checks
    (F := fun degree ↦ ∀ t : Bool, height100ArchivedBlock 18 t degree =
      height100RoundedBlock height100ArchivedTrace t 18 degree) (by
        intro q
        fin_cases q <;> decide +kernel) k base

#print axioms height100_archive_trace_18
#print axioms height100_archive_block_18

theorem height100_archive_trace_19 (j : Fin 2) :
    ∀ i : Fin 96, Height100PanelTraceAgrees height100ArchivedInitialPhase height100ArchivedPhaseStep
      height100ArchivedTrace (height100PanelIndex 19 j) i := by
  intro i
  exact height100_node_checks
    (F := fun n ↦ Height100PanelTraceAgrees height100ArchivedInitialPhase height100ArchivedPhaseStep
      height100ArchivedTrace (height100PanelIndex 19 j) n) (by
        intro q
        fin_cases j <;> fin_cases q <;> decide +kernel) i

theorem height100_archive_block_19 (base : Bool) (k : Fin 64) :
    height100ArchivedBlock 19 base k = height100RoundedBlock height100ArchivedTrace base 19 k := by
  exact height100_degree_checks
    (F := fun degree ↦ ∀ t : Bool, height100ArchivedBlock 19 t degree =
      height100RoundedBlock height100ArchivedTrace t 19 degree) (by
        intro q
        fin_cases q <;> decide +kernel) k base

#print axioms height100_archive_trace_19
#print axioms height100_archive_block_19

end FieldTarget
