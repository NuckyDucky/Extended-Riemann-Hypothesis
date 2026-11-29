import Height58IntegerTrace.Table

namespace FieldTarget

set_option exponentiation.threshold 1024
set_option maxRecDepth 16384
set_option maxHeartbeats 0

theorem height58_archive_trace_24 (j : Fin 4) :
    ∀ i : Fin 24, RefinedPanelTraceAgrees height58ArchiveInitialPhase height58ArchivedPhaseStep
      height58GaussTrace (refinedPanelIndex 24 j) i := by
  fin_cases j <;> decide +kernel

theorem height58_archive_block_24 (base : Bool) (k : Fin 48) :
    height58ArchiveCoefficient 24 base k = height58RoundedBlock height58GaussTrace base 24 k := by
  exact height58_degree_checks
    (P := fun degree ↦ ∀ t : Bool, height58ArchiveCoefficient 24 t degree =
      height58RoundedBlock height58GaussTrace t 24 degree) (by
        intro q
        fin_cases q <;> decide +kernel) k base

#print axioms height58_archive_trace_24
#print axioms height58_archive_block_24

theorem height58_archive_trace_25 (j : Fin 4) :
    ∀ i : Fin 24, RefinedPanelTraceAgrees height58ArchiveInitialPhase height58ArchivedPhaseStep
      height58GaussTrace (refinedPanelIndex 25 j) i := by
  fin_cases j <;> decide +kernel

theorem height58_archive_block_25 (base : Bool) (k : Fin 48) :
    height58ArchiveCoefficient 25 base k = height58RoundedBlock height58GaussTrace base 25 k := by
  exact height58_degree_checks
    (P := fun degree ↦ ∀ t : Bool, height58ArchiveCoefficient 25 t degree =
      height58RoundedBlock height58GaussTrace t 25 degree) (by
        intro q
        fin_cases q <;> decide +kernel) k base

#print axioms height58_archive_trace_25
#print axioms height58_archive_block_25

theorem height58_archive_trace_26 (j : Fin 4) :
    ∀ i : Fin 24, RefinedPanelTraceAgrees height58ArchiveInitialPhase height58ArchivedPhaseStep
      height58GaussTrace (refinedPanelIndex 26 j) i := by
  fin_cases j <;> decide +kernel

theorem height58_archive_block_26 (base : Bool) (k : Fin 48) :
    height58ArchiveCoefficient 26 base k = height58RoundedBlock height58GaussTrace base 26 k := by
  exact height58_degree_checks
    (P := fun degree ↦ ∀ t : Bool, height58ArchiveCoefficient 26 t degree =
      height58RoundedBlock height58GaussTrace t 26 degree) (by
        intro q
        fin_cases q <;> decide +kernel) k base

#print axioms height58_archive_trace_26
#print axioms height58_archive_block_26

theorem height58_archive_trace_27 (j : Fin 4) :
    ∀ i : Fin 24, RefinedPanelTraceAgrees height58ArchiveInitialPhase height58ArchivedPhaseStep
      height58GaussTrace (refinedPanelIndex 27 j) i := by
  fin_cases j <;> decide +kernel

theorem height58_archive_block_27 (base : Bool) (k : Fin 48) :
    height58ArchiveCoefficient 27 base k = height58RoundedBlock height58GaussTrace base 27 k := by
  exact height58_degree_checks
    (P := fun degree ↦ ∀ t : Bool, height58ArchiveCoefficient 27 t degree =
      height58RoundedBlock height58GaussTrace t 27 degree) (by
        intro q
        fin_cases q <;> decide +kernel) k base

#print axioms height58_archive_trace_27
#print axioms height58_archive_block_27

theorem height58_archive_trace_28 (j : Fin 4) :
    ∀ i : Fin 24, RefinedPanelTraceAgrees height58ArchiveInitialPhase height58ArchivedPhaseStep
      height58GaussTrace (refinedPanelIndex 28 j) i := by
  fin_cases j <;> decide +kernel

theorem height58_archive_block_28 (base : Bool) (k : Fin 48) :
    height58ArchiveCoefficient 28 base k = height58RoundedBlock height58GaussTrace base 28 k := by
  exact height58_degree_checks
    (P := fun degree ↦ ∀ t : Bool, height58ArchiveCoefficient 28 t degree =
      height58RoundedBlock height58GaussTrace t 28 degree) (by
        intro q
        fin_cases q <;> decide +kernel) k base

#print axioms height58_archive_trace_28
#print axioms height58_archive_block_28

theorem height58_archive_trace_29 (j : Fin 4) :
    ∀ i : Fin 24, RefinedPanelTraceAgrees height58ArchiveInitialPhase height58ArchivedPhaseStep
      height58GaussTrace (refinedPanelIndex 29 j) i := by
  fin_cases j <;> decide +kernel

theorem height58_archive_block_29 (base : Bool) (k : Fin 48) :
    height58ArchiveCoefficient 29 base k = height58RoundedBlock height58GaussTrace base 29 k := by
  exact height58_degree_checks
    (P := fun degree ↦ ∀ t : Bool, height58ArchiveCoefficient 29 t degree =
      height58RoundedBlock height58GaussTrace t 29 degree) (by
        intro q
        fin_cases q <;> decide +kernel) k base

#print axioms height58_archive_trace_29
#print axioms height58_archive_block_29

theorem height58_archive_trace_30 (j : Fin 4) :
    ∀ i : Fin 24, RefinedPanelTraceAgrees height58ArchiveInitialPhase height58ArchivedPhaseStep
      height58GaussTrace (refinedPanelIndex 30 j) i := by
  fin_cases j <;> decide +kernel

theorem height58_archive_block_30 (base : Bool) (k : Fin 48) :
    height58ArchiveCoefficient 30 base k = height58RoundedBlock height58GaussTrace base 30 k := by
  exact height58_degree_checks
    (P := fun degree ↦ ∀ t : Bool, height58ArchiveCoefficient 30 t degree =
      height58RoundedBlock height58GaussTrace t 30 degree) (by
        intro q
        fin_cases q <;> decide +kernel) k base

#print axioms height58_archive_trace_30
#print axioms height58_archive_block_30

theorem height58_archive_trace_31 (j : Fin 4) :
    ∀ i : Fin 24, RefinedPanelTraceAgrees height58ArchiveInitialPhase height58ArchivedPhaseStep
      height58GaussTrace (refinedPanelIndex 31 j) i := by
  fin_cases j <;> decide +kernel

theorem height58_archive_block_31 (base : Bool) (k : Fin 48) :
    height58ArchiveCoefficient 31 base k = height58RoundedBlock height58GaussTrace base 31 k := by
  exact height58_degree_checks
    (P := fun degree ↦ ∀ t : Bool, height58ArchiveCoefficient 31 t degree =
      height58RoundedBlock height58GaussTrace t 31 degree) (by
        intro q
        fin_cases q <;> decide +kernel) k base

#print axioms height58_archive_trace_31
#print axioms height58_archive_block_31

end FieldTarget
