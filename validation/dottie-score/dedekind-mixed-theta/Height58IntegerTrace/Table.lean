import Height58IntegerTrace.Arithmetic
import Height58IntegerTrace.Panels00
import Height58IntegerTrace.Panels01
import Height58IntegerTrace.Panels02
import Height58IntegerTrace.Panels03
import Height58IntegerTrace.Seeds

namespace FieldTarget

private def archivedTracePanels : Array (Array (Array GaussPanelTrace)) := #[
  height58TraceData00, height58TraceData01, height58TraceData02, height58TraceData03,
  height58TraceData04, height58TraceData05, height58TraceData06, height58TraceData07,
  height58TraceData08, height58TraceData09, height58TraceData10, height58TraceData11,
  height58TraceData12, height58TraceData13, height58TraceData14, height58TraceData15,
  height58TraceData16, height58TraceData17, height58TraceData18, height58TraceData19,
  height58TraceData20, height58TraceData21, height58TraceData22, height58TraceData23,
  height58TraceData24, height58TraceData25, height58TraceData26, height58TraceData27,
  height58TraceData28, height58TraceData29, height58TraceData30, height58TraceData31
]

private def archivedSubtotals : Array (Array (GaussianInt × GaussianInt)) := #[
  height58CoefficientData00, height58CoefficientData01, height58CoefficientData02, height58CoefficientData03,
  height58CoefficientData04, height58CoefficientData05, height58CoefficientData06, height58CoefficientData07,
  height58CoefficientData08, height58CoefficientData09, height58CoefficientData10, height58CoefficientData11,
  height58CoefficientData12, height58CoefficientData13, height58CoefficientData14, height58CoefficientData15,
  height58CoefficientData16, height58CoefficientData17, height58CoefficientData18, height58CoefficientData19,
  height58CoefficientData20, height58CoefficientData21, height58CoefficientData22, height58CoefficientData23,
  height58CoefficientData24, height58CoefficientData25, height58CoefficientData26, height58CoefficientData27,
  height58CoefficientData28, height58CoefficientData29, height58CoefficientData30, height58CoefficientData31
]

def height58GaussTrace (p : Fin 128) (i : Fin 24) : GaussPanelTrace :=
  let block := archivedTracePanels[p.val / 4]!
  let panel := block[p.val % 4]!
  panel[i.val]!

def height58ArchiveCoefficient (g : Fin 32) (base : Bool) (k : ℕ) : GaussianInt :=
  let block := archivedSubtotals[g.val]!
  let coeff := block[k]!
  if base then coeff.1 else coeff.2

def height58ArchiveInitialPhase (i : Fin 24) : GaussPhaseTriple :=
  height58ArchivedInitialPhases[i.val]!

/-- Check each of the 48 degrees by indexing a batch of eight. -/
theorem height58_degree_checks {P : ℕ → Prop}
    (h : ∀ (q : Fin 6) (r : Fin 8), P (8 * q.val + r.val)) (k : Fin 48) : P k := by
  have hIndex : 8 * (k.val / 8) + k.val % 8 = k.val := by omega
  have hQuotient : k.val / 8 < 6 := by omega
  have hRemainder : k.val % 8 < 8 := by omega
  have hValue := h ⟨k.val / 8, hQuotient⟩ ⟨k.val % 8, hRemainder⟩
  exact hIndex ▸ hValue

end FieldTarget
