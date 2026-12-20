import HelixThinPatterns

/-! From arbitrary ternary visits to one incomparable set per axis. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset ArithmeticFunction
variable {N d m t : ℕ}


variable {ι : Type*}

/-- A family separates in both directions. Equivalently its members
form an antichain and different axes have different members. -/
def witnesses (F : Fin d → Finset ι) : Prop :=
  ∀ i j, i ≠ j → ∃ l, l ∈ F i ∧ l ∉ F j

/-- Mark one axis of any visit which misses digit 1. -/
def markOne (e : Fin d → ℕ) : Option (Fin d) :=
  if h : ∃ i, missed (e i) = 1 then some h.choose else none

theorem markOne_some {e : Fin d → ℕ} {i : Fin d} (h : markOne e = some i) :
    missed (e i) = 1 := by
  unfold markOne at h
  split at h
  · rename_i he
    exact Option.some.inj h ▸ he.choose_spec
  · contradiction

theorem markOne_none {e : Fin d → ℕ} (h : markOne e = none) (i : Fin d) :
    missed (e i) ≠ 1 := by
  intro he
  simp [markOne,show ∃ j, missed (e j) = 1 from ⟨i,he⟩] at h

variable [Fintype ι] {q : ι → Fin d → ℕ}

/-- Marked axes receive disjoint sets of visits. Every other axis uses
only visits without a mark, keeping the ones that miss digit 2. -/
def visitSet (q : ι → Fin d → ℕ) (i : Fin d) : Finset ι :=
  if ∃ l, markOne (q l) = some i then univ.filter fun l => markOne (q l) = some i
  else univ.filter fun l => markOne (q l) = none ∧ missed (q l i) = 2

omit [Fintype ι] in
/-- If both requested axes are unmarked, any visit answering their
request must itself be unmarked. This includes i = j. -/
theorem clean_visit (h : coversThin q) {i j : Fin d}
    (hi : ¬∃ l, markOne (q l) = some i) (hj : ¬∃ l, markOne (q l) = some j) :
    ∃ l, markOne (q l) = none ∧ missed (q l i) = 2 ∧
      (i ≠ j → missed (q l j) ≠ 2) := by
  obtain ⟨l,hl⟩ := h _ (pairWord_thin i j)
  have hc : markOne (q l) = none := by
    cases he : markOne (q l) with
    | none => rfl
    | some x =>
      have hx : pairWord i j x ≠ 1 := (markOne_some he) ▸ hl x
      rcases empty_on_other hx with rfl|rfl
      · exact (hi ⟨l,he⟩).elim
      · exact (hj ⟨l,he⟩).elim
  refine ⟨l,hc,?_,?_⟩
  · have h0 : 0 ≠ missed (q l i) := by simpa [pairWord] using hl i
    have h1 := markOne_none hc i
    omega
  · intro hij
    exact Ne.symm (by simpa [pairWord,Ne.symm hij] using hl j)

theorem visitSet_witnesses (h : coversThin q) : witnesses (visitSet q) := by
  intro i j hij
  by_cases hi : ∃ l, markOne (q l) = some i
  · obtain ⟨l,hl⟩ := hi
    refine ⟨l,by simp [visitSet,show ∃ t, markOne (q t) = some i from ⟨l,hl⟩,hl],?_⟩
    unfold visitSet
    split <;> simp [hl,hij]
  by_cases hj : ∃ l, markOne (q l) = some j
  · obtain ⟨l,hl,hm,_⟩ := clean_visit h hi hi
    exact ⟨l,by simp [visitSet,hi,hl,hm],by simp [visitSet,hj,hl]⟩
  · obtain ⟨l,hl,hm,hn⟩ := clean_visit h hi hj
    exact ⟨l,by simp [visitSet,hi,hl,hm],by simp [visitSet,hj,hl,hn hij]⟩

#print axioms clean_visit
#print axioms visitSet_witnesses
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
