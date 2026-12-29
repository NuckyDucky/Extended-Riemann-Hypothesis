import LibrarianHelixFaults29
import HelixBinaryExact
import HelixMiddleLayer

noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census.Faults29
open Finset ArithmeticFunction
variable {ι : Type} [DecidableEq ι] {d q e s : ℕ} {ps : List ℕ}

def Directed (q : ℕ) (F : Fin d → Finset ι) : Prop :=
  ∀ i j, i ≠ j → q ≤ (F i \ F j).card

variable [Fintype ι]

def remaining (F : Fin d → Finset ι) (B : Finset ι) (i : Fin d) :
    Finset {l // l ∉ B} := univ.filter fun l => l.val ∈ F i

theorem restrict_plan (F : Fin d → Finset ι) (B : Finset ι) :
    binaryPlan (remaining F B) = fun l : {l // l ∉ B} => binaryPlan F l.val := by
  funext l i
  simp [binaryPlan, remaining]

theorem survive {F : Fin d → Finset ι} (h : Directed q F)
    (B : Finset ι) (hb : B.card < q) : witnesses (remaining F B) := by
  intro i j hij
  have hn : ¬ (F i \ F j) ⊆ B :=
    fun hsub => (not_le_of_gt hb) ((h i j hij).trans (card_le_card hsub))
  obtain ⟨l,hl,hout⟩ := not_subset.mp hn
  obtain ⟨hi,hj⟩ := mem_sdiff.mp hl
  exact ⟨⟨l,hout⟩,by simp [remaining,hi],by simp [remaining,hj]⟩

theorem binary_iff (hd : 2 ≤ d) (F : Fin d → Finset ι) :
    Visible 6 q (binaryPlan F) ↔ Directed q F := by
  constructor
  · intro h i j hij
    by_contra! hb
    have ht := (h (F i \ F j) hb).coversThin (by decide)
      (by decide +kernel) (by decide +kernel)
    obtain ⟨l,hl⟩ := ht _ (pairWord_thin i j)
    apply l.property
    apply mem_sdiff.mpr
    constructor
    · by_contra hi
      exact hl i (by simp [pairWord,binaryPlan,hi,missed])
    · intro hj
      exact hl j (by simp [pairWord,binaryPlan,hj,hij.symm,missed])
  · intro h B hb
    have ht := binary_covers hd (survive h B hb)
    rw [restrict_plan] at ht
    exact ht.covers (by decide) (by decide +kernel) (by decide +kernel)

theorem dense_iff (hi : independent ps) (hd : 2 ≤ ps.length)
    (F : Fin ps.length → Finset ι)
    (hdense : ∀ l, 4 ≤ (switched (binaryPlan F l)).card) :
    Distance ps 6 q (binaryPlan F) ↔ Directed q F := by
  constructor
  · exact fun h => (binary_iff hd F).mp (necessary hi (by decide) h)
  · intro h B hb
    rw [← restrict_plan]
    apply binary_exact hi hd (survive h B hb)
    rw [restrict_plan]
    exact fun l => hdense l.val

theorem dense_corrects (hi : independent ps) (hd : 2 ≤ ps.length)
    (F : Fin ps.length → Finset ι)
    (hdense : ∀ l, 4 ≤ (switched (binaryPlan F l)).card) :
    Corrects ps 6 e s (binaryPlan F) ↔ Directed (2*e+s+1) F :=
  corrects_iff.trans (dense_iff hi hd F hdense)

/-- Each unmarked pair has q distinct witnesses even after discarding all marked rows. -/
theorem clean_directed {p : ι → Fin d → ℕ} (h : Visible 6 q p)
    {i j : Fin d} (hij : i ≠ j)
    (hi : ¬∃ l, markOne (p l) = some i) (hj : ¬∃ l, markOne (p l) = some j) :
    q ≤ (visitSet p i \ visitSet p j).card := by
  by_contra! hb
  have ht := (h (visitSet p i \ visitSet p j) hb).coversThin (by decide)
    (by decide +kernel) (by decide +kernel)
  obtain ⟨l,hl,h₁,h₂⟩ := clean_visit ht (i:=i) (j:=j)
    (fun ⟨k,hk⟩ => hi ⟨k.val,hk⟩) (fun ⟨k,hk⟩ => hj ⟨k.val,hk⟩)
  change markOne (p l.val) = none at hl
  change missed (p l.val i) = 2 at h₁
  have hn : missed (p l.val j) ≠ 2 := h₂ hij
  exact l.property (mem_sdiff.mpr ⟨by simp [visitSet,hi,hl,h₁],
    by simp [visitSet,hj,hl,hn]⟩)

#print axioms restrict_plan
#print axioms survive
#print axioms binary_iff
#print axioms dense_iff
#print axioms dense_corrects
#print axioms clean_directed
end FieldTarget.CylinderThesis.Ellipse.Corners.Census.Faults29
