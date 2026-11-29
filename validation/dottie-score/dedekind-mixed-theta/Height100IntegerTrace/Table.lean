import Height100IntegerTrace.Arithmetic
import Height100IntegerTrace.Seeds
import Height100IntegerTrace.Panels00
import Height100IntegerTrace.Panels01
import Height100IntegerTrace.Panels02
import Height100IntegerTrace.Panels03
import Height100IntegerTrace.Panels04
import Height100IntegerTrace.Panels05
import Height100IntegerTrace.Panels06
import Height100IntegerTrace.Panels07

namespace FieldTarget

def height100ArchivedInitialPhase (i : Fin 96) : GaussPhaseTriple :=
  height100InitialPhaseData[i.val]?.getD default

private def traceGroups : Array (Array (Array GaussPanelTrace)) := #[
  height100TraceData00, height100TraceData01, height100TraceData02, height100TraceData03,
  height100TraceData04, height100TraceData05, height100TraceData06, height100TraceData07,
  height100TraceData08, height100TraceData09, height100TraceData10, height100TraceData11,
  height100TraceData12, height100TraceData13, height100TraceData14, height100TraceData15,
  height100TraceData16, height100TraceData17, height100TraceData18, height100TraceData19,
  height100TraceData20, height100TraceData21, height100TraceData22, height100TraceData23,
  height100TraceData24, height100TraceData25, height100TraceData26, height100TraceData27,
  height100TraceData28, height100TraceData29, height100TraceData30, height100TraceData31
]

private def blockGroups : Array (Array (GaussianInt × GaussianInt)) := #[
  height100BlockData00, height100BlockData01, height100BlockData02, height100BlockData03,
  height100BlockData04, height100BlockData05, height100BlockData06, height100BlockData07,
  height100BlockData08, height100BlockData09, height100BlockData10, height100BlockData11,
  height100BlockData12, height100BlockData13, height100BlockData14, height100BlockData15,
  height100BlockData16, height100BlockData17, height100BlockData18, height100BlockData19,
  height100BlockData20, height100BlockData21, height100BlockData22, height100BlockData23,
  height100BlockData24, height100BlockData25, height100BlockData26, height100BlockData27,
  height100BlockData28, height100BlockData29, height100BlockData30, height100BlockData31
]

def height100ArchivedTrace (p : Fin 64) (i : Fin 96) : GaussPanelTrace :=
  let group := traceGroups[p.val / 2]?.getD #[]
  let panel := group[p.val % 2]?.getD #[]
  panel[i.val]?.getD default

def height100ArchivedBlock (g : Fin 32) (base : Bool) (k : ℕ) : GaussianInt :=
  let block := blockGroups[g.val]?.getD #[]
  let pair := block[k]?.getD (0, 0)
  if base then pair.1 else pair.2

theorem height100_node_checks {F : Fin 96 → Prop}
    (h : ∀ (q : Fin 8) (r : Fin 12), F ⟨q.val * 12 + r.val, by omega⟩)
    (i : Fin 96) : F i := by
  let q : Fin 8 := ⟨i.val / 12, by omega⟩
  let r : Fin 12 := ⟨i.val % 12, Nat.mod_lt _ (by decide)⟩
  have hIndex : (⟨q.val * 12 + r.val, by omega⟩ : Fin 96) = i := by
    apply Fin.ext
    change i.val / 12 * 12 + i.val % 12 = i.val
    omega
  rw [← hIndex]
  exact h q r

theorem height100_degree_checks {F : ℕ → Prop}
    (h : ∀ (q r : Fin 8), F (q.val * 8 + r.val)) (k : Fin 64) : F k.val := by
  let q : Fin 8 := ⟨k.val / 8, by omega⟩
  let r : Fin 8 := ⟨k.val % 8, Nat.mod_lt _ (by decide)⟩
  have hIndex : q.val * 8 + r.val = k.val := by dsimp only [q, r]; omega
  simpa only [hIndex] using h q r

end FieldTarget
