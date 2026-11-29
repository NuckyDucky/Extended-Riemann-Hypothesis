import Height58IntegerTrace.Table

namespace FieldTarget

set_option exponentiation.threshold 1024
set_option maxRecDepth 16384
set_option maxHeartbeats 0

theorem height58_archive_trace_16 (j : Fin 4) :
    ∀ i : Fin 24, RefinedPanelTraceAgrees height58ArchiveInitialPhase height58ArchivedPhaseStep
      height58GaussTrace (refinedPanelIndex 16 j) i := by
  fin_cases j <;> decide +kernel

theorem height58_archive_block_16 (base : Bool) (k : Fin 48) :
    height58ArchiveCoefficient 16 base k = height58RoundedBlock height58GaussTrace base 16 k := by
  exact height58_degree_checks
    (P := fun degree ↦ ∀ t : Bool, height58ArchiveCoefficient 16 t degree =
      height58RoundedBlock height58GaussTrace t 16 degree) (by
        intro q
        fin_cases q <;> decide +kernel) k base

#print axioms height58_archive_trace_16
#print axioms height58_archive_block_16

theorem height58_archive_trace_17 (j : Fin 4) :
    ∀ i : Fin 24, RefinedPanelTraceAgrees height58ArchiveInitialPhase height58ArchivedPhaseStep
      height58GaussTrace (refinedPanelIndex 17 j) i := by
  fin_cases j <;> decide +kernel

theorem height58_archive_block_17 (base : Bool) (k : Fin 48) :
    height58ArchiveCoefficient 17 base k = height58RoundedBlock height58GaussTrace base 17 k := by
  exact height58_degree_checks
    (P := fun degree ↦ ∀ t : Bool, height58ArchiveCoefficient 17 t degree =
      height58RoundedBlock height58GaussTrace t 17 degree) (by
        intro q
        fin_cases q <;> decide +kernel) k base

#print axioms height58_archive_trace_17
#print axioms height58_archive_block_17

theorem height58_archive_trace_18 (j : Fin 4) :
    ∀ i : Fin 24, RefinedPanelTraceAgrees height58ArchiveInitialPhase height58ArchivedPhaseStep
      height58GaussTrace (refinedPanelIndex 18 j) i := by
  fin_cases j <;> decide +kernel

theorem height58_archive_block_18 (base : Bool) (k : Fin 48) :
    height58ArchiveCoefficient 18 base k = height58RoundedBlock height58GaussTrace base 18 k := by
  exact height58_degree_checks
    (P := fun degree ↦ ∀ t : Bool, height58ArchiveCoefficient 18 t degree =
      height58RoundedBlock height58GaussTrace t 18 degree) (by
        intro q
        fin_cases q <;> decide +kernel) k base

#print axioms height58_archive_trace_18
#print axioms height58_archive_block_18

theorem height58_archive_trace_19 (j : Fin 4) :
    ∀ i : Fin 24, RefinedPanelTraceAgrees height58ArchiveInitialPhase height58ArchivedPhaseStep
      height58GaussTrace (refinedPanelIndex 19 j) i := by
  fin_cases j <;> decide +kernel

theorem height58_archive_block_19 (base : Bool) (k : Fin 48) :
    height58ArchiveCoefficient 19 base k = height58RoundedBlock height58GaussTrace base 19 k := by
  exact height58_degree_checks
    (P := fun degree ↦ ∀ t : Bool, height58ArchiveCoefficient 19 t degree =
      height58RoundedBlock height58GaussTrace t 19 degree) (by
        intro q
        fin_cases q <;> decide +kernel) k base

#print axioms height58_archive_trace_19
#print axioms height58_archive_block_19

theorem height58_archive_trace_20 (j : Fin 4) :
    ∀ i : Fin 24, RefinedPanelTraceAgrees height58ArchiveInitialPhase height58ArchivedPhaseStep
      height58GaussTrace (refinedPanelIndex 20 j) i := by
  fin_cases j <;> decide +kernel

theorem height58_archive_block_20 (base : Bool) (k : Fin 48) :
    height58ArchiveCoefficient 20 base k = height58RoundedBlock height58GaussTrace base 20 k := by
  exact height58_degree_checks
    (P := fun degree ↦ ∀ t : Bool, height58ArchiveCoefficient 20 t degree =
      height58RoundedBlock height58GaussTrace t 20 degree) (by
        intro q
        fin_cases q <;> decide +kernel) k base

#print axioms height58_archive_trace_20
#print axioms height58_archive_block_20

theorem height58_archive_trace_21 (j : Fin 4) :
    ∀ i : Fin 24, RefinedPanelTraceAgrees height58ArchiveInitialPhase height58ArchivedPhaseStep
      height58GaussTrace (refinedPanelIndex 21 j) i := by
  fin_cases j <;> decide +kernel

theorem height58_archive_block_21 (base : Bool) (k : Fin 48) :
    height58ArchiveCoefficient 21 base k = height58RoundedBlock height58GaussTrace base 21 k := by
  exact height58_degree_checks
    (P := fun degree ↦ ∀ t : Bool, height58ArchiveCoefficient 21 t degree =
      height58RoundedBlock height58GaussTrace t 21 degree) (by
        intro q
        fin_cases q <;> decide +kernel) k base

#print axioms height58_archive_trace_21
#print axioms height58_archive_block_21

theorem height58_archive_trace_22 (j : Fin 4) :
    ∀ i : Fin 24, RefinedPanelTraceAgrees height58ArchiveInitialPhase height58ArchivedPhaseStep
      height58GaussTrace (refinedPanelIndex 22 j) i := by
  fin_cases j <;> decide +kernel

theorem height58_archive_block_22 (base : Bool) (k : Fin 48) :
    height58ArchiveCoefficient 22 base k = height58RoundedBlock height58GaussTrace base 22 k := by
  exact height58_degree_checks
    (P := fun degree ↦ ∀ t : Bool, height58ArchiveCoefficient 22 t degree =
      height58RoundedBlock height58GaussTrace t 22 degree) (by
        intro q
        fin_cases q <;> decide +kernel) k base

#print axioms height58_archive_trace_22
#print axioms height58_archive_block_22

theorem height58_archive_trace_23 (j : Fin 4) :
    ∀ i : Fin 24, RefinedPanelTraceAgrees height58ArchiveInitialPhase height58ArchivedPhaseStep
      height58GaussTrace (refinedPanelIndex 23 j) i := by
  fin_cases j <;> decide +kernel

theorem height58_archive_block_23 (base : Bool) (k : Fin 48) :
    height58ArchiveCoefficient 23 base k = height58RoundedBlock height58GaussTrace base 23 k := by
  exact height58_degree_checks
    (P := fun degree ↦ ∀ t : Bool, height58ArchiveCoefficient 23 t degree =
      height58RoundedBlock height58GaussTrace t 23 degree) (by
        intro q
        fin_cases q <;> decide +kernel) k base

#print axioms height58_archive_trace_23
#print axioms height58_archive_block_23

end FieldTarget
