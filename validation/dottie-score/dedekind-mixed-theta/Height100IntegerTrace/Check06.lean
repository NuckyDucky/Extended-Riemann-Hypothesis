import Height100IntegerTrace.Table

namespace FieldTarget

set_option exponentiation.threshold 1024
set_option maxRecDepth 16384
set_option maxHeartbeats 0

theorem height100_archive_trace_24 (j : Fin 2) :
    ∀ i : Fin 96, Height100PanelTraceAgrees height100ArchivedInitialPhase height100ArchivedPhaseStep
      height100ArchivedTrace (height100PanelIndex 24 j) i := by
  intro i
  exact height100_node_checks
    (F := fun n ↦ Height100PanelTraceAgrees height100ArchivedInitialPhase height100ArchivedPhaseStep
      height100ArchivedTrace (height100PanelIndex 24 j) n) (by
        intro q
        fin_cases j <;> fin_cases q <;> decide +kernel) i

theorem height100_archive_block_24 (base : Bool) (k : Fin 64) :
    height100ArchivedBlock 24 base k = height100RoundedBlock height100ArchivedTrace base 24 k := by
  exact height100_degree_checks
    (F := fun degree ↦ ∀ t : Bool, height100ArchivedBlock 24 t degree =
      height100RoundedBlock height100ArchivedTrace t 24 degree) (by
        intro q
        fin_cases q <;> decide +kernel) k base

#print axioms height100_archive_trace_24
#print axioms height100_archive_block_24

theorem height100_archive_trace_25 (j : Fin 2) :
    ∀ i : Fin 96, Height100PanelTraceAgrees height100ArchivedInitialPhase height100ArchivedPhaseStep
      height100ArchivedTrace (height100PanelIndex 25 j) i := by
  intro i
  exact height100_node_checks
    (F := fun n ↦ Height100PanelTraceAgrees height100ArchivedInitialPhase height100ArchivedPhaseStep
      height100ArchivedTrace (height100PanelIndex 25 j) n) (by
        intro q
        fin_cases j <;> fin_cases q <;> decide +kernel) i

theorem height100_archive_block_25 (base : Bool) (k : Fin 64) :
    height100ArchivedBlock 25 base k = height100RoundedBlock height100ArchivedTrace base 25 k := by
  exact height100_degree_checks
    (F := fun degree ↦ ∀ t : Bool, height100ArchivedBlock 25 t degree =
      height100RoundedBlock height100ArchivedTrace t 25 degree) (by
        intro q
        fin_cases q <;> decide +kernel) k base

#print axioms height100_archive_trace_25
#print axioms height100_archive_block_25

theorem height100_archive_trace_26 (j : Fin 2) :
    ∀ i : Fin 96, Height100PanelTraceAgrees height100ArchivedInitialPhase height100ArchivedPhaseStep
      height100ArchivedTrace (height100PanelIndex 26 j) i := by
  intro i
  exact height100_node_checks
    (F := fun n ↦ Height100PanelTraceAgrees height100ArchivedInitialPhase height100ArchivedPhaseStep
      height100ArchivedTrace (height100PanelIndex 26 j) n) (by
        intro q
        fin_cases j <;> fin_cases q <;> decide +kernel) i

theorem height100_archive_block_26 (base : Bool) (k : Fin 64) :
    height100ArchivedBlock 26 base k = height100RoundedBlock height100ArchivedTrace base 26 k := by
  exact height100_degree_checks
    (F := fun degree ↦ ∀ t : Bool, height100ArchivedBlock 26 t degree =
      height100RoundedBlock height100ArchivedTrace t 26 degree) (by
        intro q
        fin_cases q <;> decide +kernel) k base

#print axioms height100_archive_trace_26
#print axioms height100_archive_block_26

theorem height100_archive_trace_27 (j : Fin 2) :
    ∀ i : Fin 96, Height100PanelTraceAgrees height100ArchivedInitialPhase height100ArchivedPhaseStep
      height100ArchivedTrace (height100PanelIndex 27 j) i := by
  intro i
  exact height100_node_checks
    (F := fun n ↦ Height100PanelTraceAgrees height100ArchivedInitialPhase height100ArchivedPhaseStep
      height100ArchivedTrace (height100PanelIndex 27 j) n) (by
        intro q
        fin_cases j <;> fin_cases q <;> decide +kernel) i

theorem height100_archive_block_27 (base : Bool) (k : Fin 64) :
    height100ArchivedBlock 27 base k = height100RoundedBlock height100ArchivedTrace base 27 k := by
  exact height100_degree_checks
    (F := fun degree ↦ ∀ t : Bool, height100ArchivedBlock 27 t degree =
      height100RoundedBlock height100ArchivedTrace t 27 degree) (by
        intro q
        fin_cases q <;> decide +kernel) k base

#print axioms height100_archive_trace_27
#print axioms height100_archive_block_27

end FieldTarget
