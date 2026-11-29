import Height58IntegerTrace.Table

namespace FieldTarget

set_option exponentiation.threshold 1024
set_option maxRecDepth 16384
set_option maxHeartbeats 0

theorem height58_archive_trace_00 (j : Fin 4) :
    ∀ i : Fin 24, RefinedPanelTraceAgrees height58ArchiveInitialPhase height58ArchivedPhaseStep
      height58GaussTrace (refinedPanelIndex 0 j) i := by
  fin_cases j <;> decide +kernel

theorem height58_archive_block_00 (base : Bool) (k : Fin 48) :
    height58ArchiveCoefficient 0 base k = height58RoundedBlock height58GaussTrace base 0 k := by
  exact height58_degree_checks
    (P := fun degree ↦ ∀ t : Bool, height58ArchiveCoefficient 0 t degree =
      height58RoundedBlock height58GaussTrace t 0 degree) (by
        intro q
        fin_cases q <;> decide +kernel) k base

#print axioms height58_archive_trace_00
#print axioms height58_archive_block_00

theorem height58_archive_trace_01 (j : Fin 4) :
    ∀ i : Fin 24, RefinedPanelTraceAgrees height58ArchiveInitialPhase height58ArchivedPhaseStep
      height58GaussTrace (refinedPanelIndex 1 j) i := by
  fin_cases j <;> decide +kernel

theorem height58_archive_block_01 (base : Bool) (k : Fin 48) :
    height58ArchiveCoefficient 1 base k = height58RoundedBlock height58GaussTrace base 1 k := by
  exact height58_degree_checks
    (P := fun degree ↦ ∀ t : Bool, height58ArchiveCoefficient 1 t degree =
      height58RoundedBlock height58GaussTrace t 1 degree) (by
        intro q
        fin_cases q <;> decide +kernel) k base

#print axioms height58_archive_trace_01
#print axioms height58_archive_block_01

theorem height58_archive_trace_02 (j : Fin 4) :
    ∀ i : Fin 24, RefinedPanelTraceAgrees height58ArchiveInitialPhase height58ArchivedPhaseStep
      height58GaussTrace (refinedPanelIndex 2 j) i := by
  fin_cases j <;> decide +kernel

theorem height58_archive_block_02 (base : Bool) (k : Fin 48) :
    height58ArchiveCoefficient 2 base k = height58RoundedBlock height58GaussTrace base 2 k := by
  exact height58_degree_checks
    (P := fun degree ↦ ∀ t : Bool, height58ArchiveCoefficient 2 t degree =
      height58RoundedBlock height58GaussTrace t 2 degree) (by
        intro q
        fin_cases q <;> decide +kernel) k base

#print axioms height58_archive_trace_02
#print axioms height58_archive_block_02

theorem height58_archive_trace_03 (j : Fin 4) :
    ∀ i : Fin 24, RefinedPanelTraceAgrees height58ArchiveInitialPhase height58ArchivedPhaseStep
      height58GaussTrace (refinedPanelIndex 3 j) i := by
  fin_cases j <;> decide +kernel

theorem height58_archive_block_03 (base : Bool) (k : Fin 48) :
    height58ArchiveCoefficient 3 base k = height58RoundedBlock height58GaussTrace base 3 k := by
  exact height58_degree_checks
    (P := fun degree ↦ ∀ t : Bool, height58ArchiveCoefficient 3 t degree =
      height58RoundedBlock height58GaussTrace t 3 degree) (by
        intro q
        fin_cases q <;> decide +kernel) k base

#print axioms height58_archive_trace_03
#print axioms height58_archive_block_03

theorem height58_archive_trace_04 (j : Fin 4) :
    ∀ i : Fin 24, RefinedPanelTraceAgrees height58ArchiveInitialPhase height58ArchivedPhaseStep
      height58GaussTrace (refinedPanelIndex 4 j) i := by
  fin_cases j <;> decide +kernel

theorem height58_archive_block_04 (base : Bool) (k : Fin 48) :
    height58ArchiveCoefficient 4 base k = height58RoundedBlock height58GaussTrace base 4 k := by
  exact height58_degree_checks
    (P := fun degree ↦ ∀ t : Bool, height58ArchiveCoefficient 4 t degree =
      height58RoundedBlock height58GaussTrace t 4 degree) (by
        intro q
        fin_cases q <;> decide +kernel) k base

#print axioms height58_archive_trace_04
#print axioms height58_archive_block_04

theorem height58_archive_trace_05 (j : Fin 4) :
    ∀ i : Fin 24, RefinedPanelTraceAgrees height58ArchiveInitialPhase height58ArchivedPhaseStep
      height58GaussTrace (refinedPanelIndex 5 j) i := by
  fin_cases j <;> decide +kernel

theorem height58_archive_block_05 (base : Bool) (k : Fin 48) :
    height58ArchiveCoefficient 5 base k = height58RoundedBlock height58GaussTrace base 5 k := by
  exact height58_degree_checks
    (P := fun degree ↦ ∀ t : Bool, height58ArchiveCoefficient 5 t degree =
      height58RoundedBlock height58GaussTrace t 5 degree) (by
        intro q
        fin_cases q <;> decide +kernel) k base

#print axioms height58_archive_trace_05
#print axioms height58_archive_block_05

theorem height58_archive_trace_06 (j : Fin 4) :
    ∀ i : Fin 24, RefinedPanelTraceAgrees height58ArchiveInitialPhase height58ArchivedPhaseStep
      height58GaussTrace (refinedPanelIndex 6 j) i := by
  fin_cases j <;> decide +kernel

theorem height58_archive_block_06 (base : Bool) (k : Fin 48) :
    height58ArchiveCoefficient 6 base k = height58RoundedBlock height58GaussTrace base 6 k := by
  exact height58_degree_checks
    (P := fun degree ↦ ∀ t : Bool, height58ArchiveCoefficient 6 t degree =
      height58RoundedBlock height58GaussTrace t 6 degree) (by
        intro q
        fin_cases q <;> decide +kernel) k base

#print axioms height58_archive_trace_06
#print axioms height58_archive_block_06

theorem height58_archive_trace_07 (j : Fin 4) :
    ∀ i : Fin 24, RefinedPanelTraceAgrees height58ArchiveInitialPhase height58ArchivedPhaseStep
      height58GaussTrace (refinedPanelIndex 7 j) i := by
  fin_cases j <;> decide +kernel

theorem height58_archive_block_07 (base : Bool) (k : Fin 48) :
    height58ArchiveCoefficient 7 base k = height58RoundedBlock height58GaussTrace base 7 k := by
  exact height58_degree_checks
    (P := fun degree ↦ ∀ t : Bool, height58ArchiveCoefficient 7 t degree =
      height58RoundedBlock height58GaussTrace t 7 degree) (by
        intro q
        fin_cases q <;> decide +kernel) k base

#print axioms height58_archive_trace_07
#print axioms height58_archive_block_07

end FieldTarget
