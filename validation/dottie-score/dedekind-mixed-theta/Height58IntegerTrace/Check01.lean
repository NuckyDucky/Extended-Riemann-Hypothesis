import Height58IntegerTrace.Table

namespace FieldTarget

set_option exponentiation.threshold 1024
set_option maxRecDepth 16384
set_option maxHeartbeats 0

theorem height58_archive_trace_08 (j : Fin 4) :
    ∀ i : Fin 24, RefinedPanelTraceAgrees height58ArchiveInitialPhase height58ArchivedPhaseStep
      height58GaussTrace (refinedPanelIndex 8 j) i := by
  fin_cases j <;> decide +kernel

theorem height58_archive_block_08 (base : Bool) (k : Fin 48) :
    height58ArchiveCoefficient 8 base k = height58RoundedBlock height58GaussTrace base 8 k := by
  exact height58_degree_checks
    (P := fun degree ↦ ∀ t : Bool, height58ArchiveCoefficient 8 t degree =
      height58RoundedBlock height58GaussTrace t 8 degree) (by
        intro q
        fin_cases q <;> decide +kernel) k base

#print axioms height58_archive_trace_08
#print axioms height58_archive_block_08

theorem height58_archive_trace_09 (j : Fin 4) :
    ∀ i : Fin 24, RefinedPanelTraceAgrees height58ArchiveInitialPhase height58ArchivedPhaseStep
      height58GaussTrace (refinedPanelIndex 9 j) i := by
  fin_cases j <;> decide +kernel

theorem height58_archive_block_09 (base : Bool) (k : Fin 48) :
    height58ArchiveCoefficient 9 base k = height58RoundedBlock height58GaussTrace base 9 k := by
  exact height58_degree_checks
    (P := fun degree ↦ ∀ t : Bool, height58ArchiveCoefficient 9 t degree =
      height58RoundedBlock height58GaussTrace t 9 degree) (by
        intro q
        fin_cases q <;> decide +kernel) k base

#print axioms height58_archive_trace_09
#print axioms height58_archive_block_09

theorem height58_archive_trace_10 (j : Fin 4) :
    ∀ i : Fin 24, RefinedPanelTraceAgrees height58ArchiveInitialPhase height58ArchivedPhaseStep
      height58GaussTrace (refinedPanelIndex 10 j) i := by
  fin_cases j <;> decide +kernel

theorem height58_archive_block_10 (base : Bool) (k : Fin 48) :
    height58ArchiveCoefficient 10 base k = height58RoundedBlock height58GaussTrace base 10 k := by
  exact height58_degree_checks
    (P := fun degree ↦ ∀ t : Bool, height58ArchiveCoefficient 10 t degree =
      height58RoundedBlock height58GaussTrace t 10 degree) (by
        intro q
        fin_cases q <;> decide +kernel) k base

#print axioms height58_archive_trace_10
#print axioms height58_archive_block_10

theorem height58_archive_trace_11 (j : Fin 4) :
    ∀ i : Fin 24, RefinedPanelTraceAgrees height58ArchiveInitialPhase height58ArchivedPhaseStep
      height58GaussTrace (refinedPanelIndex 11 j) i := by
  fin_cases j <;> decide +kernel

theorem height58_archive_block_11 (base : Bool) (k : Fin 48) :
    height58ArchiveCoefficient 11 base k = height58RoundedBlock height58GaussTrace base 11 k := by
  exact height58_degree_checks
    (P := fun degree ↦ ∀ t : Bool, height58ArchiveCoefficient 11 t degree =
      height58RoundedBlock height58GaussTrace t 11 degree) (by
        intro q
        fin_cases q <;> decide +kernel) k base

#print axioms height58_archive_trace_11
#print axioms height58_archive_block_11

theorem height58_archive_trace_12 (j : Fin 4) :
    ∀ i : Fin 24, RefinedPanelTraceAgrees height58ArchiveInitialPhase height58ArchivedPhaseStep
      height58GaussTrace (refinedPanelIndex 12 j) i := by
  fin_cases j <;> decide +kernel

theorem height58_archive_block_12 (base : Bool) (k : Fin 48) :
    height58ArchiveCoefficient 12 base k = height58RoundedBlock height58GaussTrace base 12 k := by
  exact height58_degree_checks
    (P := fun degree ↦ ∀ t : Bool, height58ArchiveCoefficient 12 t degree =
      height58RoundedBlock height58GaussTrace t 12 degree) (by
        intro q
        fin_cases q <;> decide +kernel) k base

#print axioms height58_archive_trace_12
#print axioms height58_archive_block_12

theorem height58_archive_trace_13 (j : Fin 4) :
    ∀ i : Fin 24, RefinedPanelTraceAgrees height58ArchiveInitialPhase height58ArchivedPhaseStep
      height58GaussTrace (refinedPanelIndex 13 j) i := by
  fin_cases j <;> decide +kernel

theorem height58_archive_block_13 (base : Bool) (k : Fin 48) :
    height58ArchiveCoefficient 13 base k = height58RoundedBlock height58GaussTrace base 13 k := by
  exact height58_degree_checks
    (P := fun degree ↦ ∀ t : Bool, height58ArchiveCoefficient 13 t degree =
      height58RoundedBlock height58GaussTrace t 13 degree) (by
        intro q
        fin_cases q <;> decide +kernel) k base

#print axioms height58_archive_trace_13
#print axioms height58_archive_block_13

theorem height58_archive_trace_14 (j : Fin 4) :
    ∀ i : Fin 24, RefinedPanelTraceAgrees height58ArchiveInitialPhase height58ArchivedPhaseStep
      height58GaussTrace (refinedPanelIndex 14 j) i := by
  fin_cases j <;> decide +kernel

theorem height58_archive_block_14 (base : Bool) (k : Fin 48) :
    height58ArchiveCoefficient 14 base k = height58RoundedBlock height58GaussTrace base 14 k := by
  exact height58_degree_checks
    (P := fun degree ↦ ∀ t : Bool, height58ArchiveCoefficient 14 t degree =
      height58RoundedBlock height58GaussTrace t 14 degree) (by
        intro q
        fin_cases q <;> decide +kernel) k base

#print axioms height58_archive_trace_14
#print axioms height58_archive_block_14

theorem height58_archive_trace_15 (j : Fin 4) :
    ∀ i : Fin 24, RefinedPanelTraceAgrees height58ArchiveInitialPhase height58ArchivedPhaseStep
      height58GaussTrace (refinedPanelIndex 15 j) i := by
  fin_cases j <;> decide +kernel

theorem height58_archive_block_15 (base : Bool) (k : Fin 48) :
    height58ArchiveCoefficient 15 base k = height58RoundedBlock height58GaussTrace base 15 k := by
  exact height58_degree_checks
    (P := fun degree ↦ ∀ t : Bool, height58ArchiveCoefficient 15 t degree =
      height58RoundedBlock height58GaussTrace t 15 degree) (by
        intro q
        fin_cases q <;> decide +kernel) k base

#print axioms height58_archive_trace_15
#print axioms height58_archive_block_15

end FieldTarget
