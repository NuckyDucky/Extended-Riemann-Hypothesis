import Height100IntegerTrace.StaticChecks
import Height100IntegerTrace.Check00
import Height100IntegerTrace.Check01
import Height100IntegerTrace.Check02
import Height100IntegerTrace.Check03
import Height100IntegerTrace.Check04
import Height100IntegerTrace.Check05
import Height100IntegerTrace.Check06
import Height100IntegerTrace.Check07

namespace FieldTarget

set_option maxRecDepth 16384

theorem height100_archived_trace_exact (p : Fin 64) (i : Fin 96) :
    height100ArchivedTrace p i = height100TrueTrace p.val i := by
  apply height100PanelTrace_eq height100_archive_initial_phases height100_archive_phase_step
  intro q j
  let g : Fin 32 := ⟨q.val / 2, by omega⟩
  let l : Fin 2 := ⟨q.val % 2, Nat.mod_lt _ (by decide)⟩
  have hIndex : height100PanelIndex g l = q := by
    apply Fin.ext
    change 2 * (q.val / 2) + q.val % 2 = q.val
    omega
  have h (block : Fin 32) (offset : Fin 2) :
      ∀ i : Fin 96, Height100PanelTraceAgrees height100ArchivedInitialPhase height100ArchivedPhaseStep
        height100ArchivedTrace (height100PanelIndex block offset) i := by
    fin_cases block
    · exact height100_archive_trace_00 offset
    · exact height100_archive_trace_01 offset
    · exact height100_archive_trace_02 offset
    · exact height100_archive_trace_03 offset
    · exact height100_archive_trace_04 offset
    · exact height100_archive_trace_05 offset
    · exact height100_archive_trace_06 offset
    · exact height100_archive_trace_07 offset
    · exact height100_archive_trace_08 offset
    · exact height100_archive_trace_09 offset
    · exact height100_archive_trace_10 offset
    · exact height100_archive_trace_11 offset
    · exact height100_archive_trace_12 offset
    · exact height100_archive_trace_13 offset
    · exact height100_archive_trace_14 offset
    · exact height100_archive_trace_15 offset
    · exact height100_archive_trace_16 offset
    · exact height100_archive_trace_17 offset
    · exact height100_archive_trace_18 offset
    · exact height100_archive_trace_19 offset
    · exact height100_archive_trace_20 offset
    · exact height100_archive_trace_21 offset
    · exact height100_archive_trace_22 offset
    · exact height100_archive_trace_23 offset
    · exact height100_archive_trace_24 offset
    · exact height100_archive_trace_25 offset
    · exact height100_archive_trace_26 offset
    · exact height100_archive_trace_27 offset
    · exact height100_archive_trace_28 offset
    · exact height100_archive_trace_29 offset
    · exact height100_archive_trace_30 offset
    · exact height100_archive_trace_31 offset
  rw [← hIndex]
  exact h g l j

theorem height100_archived_blocks_checked (g : Fin 32) (base : Bool) (k : Fin 64) :
    height100ArchivedBlock g base k = height100RoundedBlock height100ArchivedTrace base g k := by
  fin_cases g
  · exact height100_archive_block_00 base k
  · exact height100_archive_block_01 base k
  · exact height100_archive_block_02 base k
  · exact height100_archive_block_03 base k
  · exact height100_archive_block_04 base k
  · exact height100_archive_block_05 base k
  · exact height100_archive_block_06 base k
  · exact height100_archive_block_07 base k
  · exact height100_archive_block_08 base k
  · exact height100_archive_block_09 base k
  · exact height100_archive_block_10 base k
  · exact height100_archive_block_11 base k
  · exact height100_archive_block_12 base k
  · exact height100_archive_block_13 base k
  · exact height100_archive_block_14 base k
  · exact height100_archive_block_15 base k
  · exact height100_archive_block_16 base k
  · exact height100_archive_block_17 base k
  · exact height100_archive_block_18 base k
  · exact height100_archive_block_19 base k
  · exact height100_archive_block_20 base k
  · exact height100_archive_block_21 base k
  · exact height100_archive_block_22 base k
  · exact height100_archive_block_23 base k
  · exact height100_archive_block_24 base k
  · exact height100_archive_block_25 base k
  · exact height100_archive_block_26 base k
  · exact height100_archive_block_27 base k
  · exact height100_archive_block_28 base k
  · exact height100_archive_block_29 base k
  · exact height100_archive_block_30 base k
  · exact height100_archive_block_31 base k

#print axioms height100_archived_trace_exact
#print axioms height100_archived_blocks_checked

end FieldTarget
