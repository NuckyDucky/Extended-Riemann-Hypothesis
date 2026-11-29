import Height58IntegerTrace.Check00
import Height58IntegerTrace.Check01
import Height58IntegerTrace.Check02
import Height58IntegerTrace.Check03
import Height58IntegerTrace.StaticChecks

namespace FieldTarget

set_option exponentiation.threshold 1024
set_option maxRecDepth 16384
set_option maxHeartbeats 0

private theorem height58_trace_check_by_group (g : Fin 32) (j : Fin 4) (i : Fin 24) :
    RefinedPanelTraceAgrees height58ArchiveInitialPhase height58ArchivedPhaseStep
      height58GaussTrace (refinedPanelIndex g j) i := by
  fin_cases g
  · exact height58_archive_trace_00 j i
  · exact height58_archive_trace_01 j i
  · exact height58_archive_trace_02 j i
  · exact height58_archive_trace_03 j i
  · exact height58_archive_trace_04 j i
  · exact height58_archive_trace_05 j i
  · exact height58_archive_trace_06 j i
  · exact height58_archive_trace_07 j i
  · exact height58_archive_trace_08 j i
  · exact height58_archive_trace_09 j i
  · exact height58_archive_trace_10 j i
  · exact height58_archive_trace_11 j i
  · exact height58_archive_trace_12 j i
  · exact height58_archive_trace_13 j i
  · exact height58_archive_trace_14 j i
  · exact height58_archive_trace_15 j i
  · exact height58_archive_trace_16 j i
  · exact height58_archive_trace_17 j i
  · exact height58_archive_trace_18 j i
  · exact height58_archive_trace_19 j i
  · exact height58_archive_trace_20 j i
  · exact height58_archive_trace_21 j i
  · exact height58_archive_trace_22 j i
  · exact height58_archive_trace_23 j i
  · exact height58_archive_trace_24 j i
  · exact height58_archive_trace_25 j i
  · exact height58_archive_trace_26 j i
  · exact height58_archive_trace_27 j i
  · exact height58_archive_trace_28 j i
  · exact height58_archive_trace_29 j i
  · exact height58_archive_trace_30 j i
  · exact height58_archive_trace_31 j i

theorem height58_archived_trace_exact (p : Fin 128) (i : Fin 24) :
    height58GaussTrace p i = refinedPanelTrace p i := by
  apply refinedPanelTrace_eq height58_initial_phases_checked height58_phase_step_checked
  intro j t
  let g : Fin 32 := ⟨j.val / 4, by omega⟩
  let slot : Fin 4 := ⟨j.val % 4, by omega⟩
  have hIndex : refinedPanelIndex g slot = j := by
    apply Fin.ext
    change 4 * (j.val / 4) + j.val % 4 = j.val
    omega
  rw [← hIndex]
  exact height58_trace_check_by_group g slot t

theorem height58_archived_blocks_checked (g : Fin 32) (base : Bool) (k : Fin 48) :
    height58ArchiveCoefficient g base k = height58RoundedBlock height58GaussTrace base g k := by
  fin_cases g
  · exact height58_archive_block_00 base k
  · exact height58_archive_block_01 base k
  · exact height58_archive_block_02 base k
  · exact height58_archive_block_03 base k
  · exact height58_archive_block_04 base k
  · exact height58_archive_block_05 base k
  · exact height58_archive_block_06 base k
  · exact height58_archive_block_07 base k
  · exact height58_archive_block_08 base k
  · exact height58_archive_block_09 base k
  · exact height58_archive_block_10 base k
  · exact height58_archive_block_11 base k
  · exact height58_archive_block_12 base k
  · exact height58_archive_block_13 base k
  · exact height58_archive_block_14 base k
  · exact height58_archive_block_15 base k
  · exact height58_archive_block_16 base k
  · exact height58_archive_block_17 base k
  · exact height58_archive_block_18 base k
  · exact height58_archive_block_19 base k
  · exact height58_archive_block_20 base k
  · exact height58_archive_block_21 base k
  · exact height58_archive_block_22 base k
  · exact height58_archive_block_23 base k
  · exact height58_archive_block_24 base k
  · exact height58_archive_block_25 base k
  · exact height58_archive_block_26 base k
  · exact height58_archive_block_27 base k
  · exact height58_archive_block_28 base k
  · exact height58_archive_block_29 base k
  · exact height58_archive_block_30 base k
  · exact height58_archive_block_31 base k

#print axioms height58_archived_trace_exact
#print axioms height58_archived_blocks_checked

end FieldTarget
