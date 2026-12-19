import TurnHead

/-!
Use one half-open cell per label and interval of length β.
All copies within a layer obey the original strict separation rule.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.TurnSites
open Finset TurnCells

variable {ι τ α : Type*} [DecidableEq τ] [DecidableEq α]

def cell (β s : ℝ) : ℤ := ⌊s/β⌋

theorem bounds {β : ℝ} (hb : 0 < β) (s : ℝ) :
    (cell β s : ℝ)*β ≤ s ∧ s < ((cell β s : ℝ)+1)*β :=
  ⟨(le_div_iff₀ hb).mp (Int.floor_le _),(div_lt_iff₀ hb).mp (Int.lt_floor_add_one _)⟩

theorem same {β s t : ℝ} (hb : 0 < β) (h : cell β s = cell β t) :
    |s-t| < β := by
  have a := bounds hb s
  rw [h] at a
  have b := bounds hb t
  rw [abs_lt]
  constructor <;> linarith

theorem neighbors {β s t : ℝ} (hb : 0 < β)
    (h : cell β s ≤ cell β t + 1) : s-t < 2*β := by
  have ha := (bounds hb s).2
  have hb' := (bounds hb t).1
  have hc : (cell β s:ℝ) ≤ (cell β t:ℝ) + 1 := by exact_mod_cast h
  linarith [mul_le_mul_of_nonneg_right hc hb.le]

theorem near {β s t : ℝ} (hb : 0 < β) (h : |s-t| ≤ β) :
    cell β s = cell β t ∨ cell β s = cell β t + 1 ∨ cell β s + 1 = cell β t := by
  have a := bounds hb s
  have b := bounds hb t
  rw [abs_le] at h
  have h1 : (cell β s:ℝ) < (cell β t:ℝ) + 2 := by
    apply lt_of_mul_lt_mul_right _ hb.le
    linarith
  have h2 : (cell β t:ℝ) < (cell β s:ℝ) + 2 := by
    apply lt_of_mul_lt_mul_right _ hb.le
    linarith
  have u : cell β s < cell β t + 2 := by exact_mod_cast h1
  have v : cell β t < cell β s + 2 := by exact_mod_cast h2
  omega

def addr (tag : ι → τ) (t : ι → ℝ) (β : ℝ) (i : ι) (d : ℤ) : τ × ℤ :=
  (tag i, cell β (t i) + d)

variable [Fintype ι] (tag : ι → τ) (t : ι → ℝ) (β : ℝ)

def cells : Finset (τ × ℤ) :=
  univ.image (fun i => addr tag t β i 0) ∪ univ.image (fun i => addr tag t β i 1)

def here (i : ι) : ↥(cells tag t β) :=
  ⟨addr tag t β i 0,mem_union_left _ (mem_image_of_mem _ (mem_univ i))⟩

def after (i : ι) : ↥(cells tag t β) :=
  ⟨addr tag t β i 1,mem_union_right _ (mem_image_of_mem _ (mem_univ i))⟩

theorem distinct (i : ι) : here tag t β i ≠ after tag t β i := by
  simp [here,after,addr]

theorem far (hb : 0 < β) {i j : ι} (h : 2*β ≤ |t i - t j|) :
    here tag t β i ≠ here tag t β j ∧ here tag t β i ≠ after tag t β j ∧
    after tag t β i ≠ here tag t β j ∧ after tag t β i ≠ after tag t β j := by
  have d : ¬(cell β (t i) ≤ cell β (t j)+1 ∧ cell β (t j) ≤ cell β (t i)+1) := by
    intro he
    exact (not_lt.mpr h) (abs_lt.mpr ⟨by linarith [neighbors hb he.2],neighbors hb he.1⟩)
  simp only [here,after,addr,ne_eq,Subtype.mk.injEq,Prod.mk.injEq,add_zero]
  constructor
  · intro he; apply d; omega
  refine ⟨?_,?_,?_⟩ <;> intro he <;> apply d <;> omega

theorem separated (hb : 0 < β) (k : ι → α)
    (x : ↥(cells tag t β) → Option α)
    (i j : ι) (hne : i ≠ j) (ht : tag i = tag j)
    (orig : i ≠ j → k i = k j → β < |t i - t j|)
    (hi : picked (here tag t β) (after tag t β) k x i ≠ 0)
    (hj : picked (here tag t β) (after tag t β) k x j ≠ 0) :
    β < |t i - t j| := by
  obtain ⟨a,b,c⟩ := TurnCells.separated x hi hj
  by_contra! h
  rcases near hb h with e|e|e
  · have eq : here tag t β i = here tag t β j := by simp [here,addr,ht,e]
    exact h.not_gt (orig hne (c eq))
  · exact a (by simp [here,after,addr,ht,e])
  · apply b
    simp only [here,after,addr,Subtype.mk.injEq,Prod.mk.injEq,add_zero]
    exact ⟨ht,e⟩

#print axioms far
#print axioms separated
end FieldTarget.CylinderThesis.TurnSites
