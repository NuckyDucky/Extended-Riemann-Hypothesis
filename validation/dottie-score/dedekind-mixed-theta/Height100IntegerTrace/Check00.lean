import Height100IntegerTrace.Table

namespace FieldTarget

set_option exponentiation.threshold 1024
set_option maxRecDepth 16384
set_option maxHeartbeats 0

theorem height100_archive_trace_00 (j : Fin 2) :
    ∀ i : Fin 96, Height100PanelTraceAgrees height100ArchivedInitialPhase height100ArchivedPhaseStep
      height100ArchivedTrace (height100PanelIndex 0 j) i := by
  intro i
  exact height100_node_checks
    (F := fun n ↦ Height100PanelTraceAgrees height100ArchivedInitialPhase height100ArchivedPhaseStep
      height100ArchivedTrace (height100PanelIndex 0 j) n) (by
        intro q
        fin_cases j <;> fin_cases q <;> decide +kernel) i

theorem height100_archive_block_00 (base : Bool) (k : Fin 64) :
    height100ArchivedBlock 0 base k = height100RoundedBlock height100ArchivedTrace base 0 k := by
  exact height100_degree_checks
    (F := fun degree ↦ ∀ t : Bool, height100ArchivedBlock 0 t degree =
      height100RoundedBlock height100ArchivedTrace t 0 degree) (by
        intro q
        fin_cases q <;> decide +kernel) k base

#print axioms height100_archive_trace_00
#print axioms height100_archive_block_00

theorem height100_archive_trace_01 (j : Fin 2) :
    ∀ i : Fin 96, Height100PanelTraceAgrees height100ArchivedInitialPhase height100ArchivedPhaseStep
      height100ArchivedTrace (height100PanelIndex 1 j) i := by
  intro i
  exact height100_node_checks
    (F := fun n ↦ Height100PanelTraceAgrees height100ArchivedInitialPhase height100ArchivedPhaseStep
      height100ArchivedTrace (height100PanelIndex 1 j) n) (by
        intro q
        fin_cases j <;> fin_cases q <;> decide +kernel) i

theorem height100_archive_block_01 (base : Bool) (k : Fin 64) :
    height100ArchivedBlock 1 base k = height100RoundedBlock height100ArchivedTrace base 1 k := by
  exact height100_degree_checks
    (F := fun degree ↦ ∀ t : Bool, height100ArchivedBlock 1 t degree =
      height100RoundedBlock height100ArchivedTrace t 1 degree) (by
        intro q
        fin_cases q <;> decide +kernel) k base

#print axioms height100_archive_trace_01
#print axioms height100_archive_block_01

theorem height100_archive_trace_02 (j : Fin 2) :
    ∀ i : Fin 96, Height100PanelTraceAgrees height100ArchivedInitialPhase height100ArchivedPhaseStep
      height100ArchivedTrace (height100PanelIndex 2 j) i := by
  intro i
  exact height100_node_checks
    (F := fun n ↦ Height100PanelTraceAgrees height100ArchivedInitialPhase height100ArchivedPhaseStep
      height100ArchivedTrace (height100PanelIndex 2 j) n) (by
        intro q
        fin_cases j <;> fin_cases q <;> decide +kernel) i

theorem height100_archive_block_02 (base : Bool) (k : Fin 64) :
    height100ArchivedBlock 2 base k = height100RoundedBlock height100ArchivedTrace base 2 k := by
  exact height100_degree_checks
    (F := fun degree ↦ ∀ t : Bool, height100ArchivedBlock 2 t degree =
      height100RoundedBlock height100ArchivedTrace t 2 degree) (by
        intro q
        fin_cases q <;> decide +kernel) k base

#print axioms height100_archive_trace_02
#print axioms height100_archive_block_02

theorem height100_archive_trace_03 (j : Fin 2) :
    ∀ i : Fin 96, Height100PanelTraceAgrees height100ArchivedInitialPhase height100ArchivedPhaseStep
      height100ArchivedTrace (height100PanelIndex 3 j) i := by
  intro i
  exact height100_node_checks
    (F := fun n ↦ Height100PanelTraceAgrees height100ArchivedInitialPhase height100ArchivedPhaseStep
      height100ArchivedTrace (height100PanelIndex 3 j) n) (by
        intro q
        fin_cases j <;> fin_cases q <;> decide +kernel) i

theorem height100_archive_block_03 (base : Bool) (k : Fin 64) :
    height100ArchivedBlock 3 base k = height100RoundedBlock height100ArchivedTrace base 3 k := by
  exact height100_degree_checks
    (F := fun degree ↦ ∀ t : Bool, height100ArchivedBlock 3 t degree =
      height100RoundedBlock height100ArchivedTrace t 3 degree) (by
        intro q
        fin_cases q <;> decide +kernel) k base

#print axioms height100_archive_trace_03
#print axioms height100_archive_block_03

end FieldTarget
