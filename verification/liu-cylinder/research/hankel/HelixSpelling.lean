import HelixShades

/-! Words with d dividers and k stars encode d+1 consecutive runs.
The final run belongs to the residual integer. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census.Spelling
open Finset

abbrev Runs (d : ℕ) := Fin (d+1) → ℕ

def language (d k : ℕ) : Set (List Bool) :=
  {w | w.count false = d ∧ w.count true = k}

def runs (d k : ℕ) : Set (Runs d) := {r | ∑ i, r i = k}

/-- A run of stars followed by a divider and a suffix. -/
def segment (a : ℕ) (w : List Bool) := List.replicate a true ++ false :: w

theorem segment_inj {a b : ℕ} {w v : List Bool}
    (h : segment a w = segment b v) : a = b ∧ w = v := by
  induction a generalizing b with
  | zero =>
    cases b <;> simp_all [segment,List.replicate_succ]
  | succ a ih =>
    cases b with
    | zero => simp [segment,List.replicate_succ] at h
    | succ b =>
      have he : segment a w = segment b v := by
        simpa [segment,List.replicate_succ] using h
      exact ⟨congrArg Nat.succ (ih he).1,(ih he).2⟩

def spell : (d : ℕ) → Runs d → List Bool
  | 0,r => List.replicate (r 0) true
  | d+1,r => segment (r 0) (spell d (Fin.tail r))

theorem spell_injective (d : ℕ) : Function.Injective (spell d) := by
  induction d with
  | zero =>
    intro a b he
    have hx : a 0 = b 0 := by simpa [spell] using congrArg List.length he
    funext i
    rw [show i = 0 by omega,hx]
  | succ d ih =>
    intro a b he
    rw [spell,spell] at he
    obtain ⟨h₀,ht⟩ := segment_inj he
    funext i
    cases i using Fin.cases with
    | zero => exact h₀
    | succ j => exact congrFun (ih ht) j

theorem counts (d : ℕ) (r : Runs d) :
    (spell d r).count false = d ∧ (spell d r).count true = ∑ i, r i := by
  induction d with
  | zero => simp [spell,List.count_replicate]
  | succ d ih =>
    rw [spell,Fin.sum_univ_succ]
    have h := ih (Fin.tail r)
    simp [segment,h.1,h.2,Fin.tail,List.count_replicate]

theorem spell_onto (w : List Bool) (d : ℕ) (h : w.count false = d) :
    ∃ r : Runs d, spell d r = w := by
  induction w generalizing d with
  | nil =>
    simp at h
    subst d
    exact ⟨fun _ => 0,rfl⟩
  | cons a w ih =>
    cases a with
    | false =>
      have he : w.count false + 1 = d := by simpa using h
      clear h
      subst d
      obtain ⟨r,hr⟩ := ih _ rfl
      exact ⟨Fin.cons 0 r,by simp [spell,segment,hr]⟩
    | true =>
      obtain ⟨r,rfl⟩ := ih d (by simpa using h)
      refine ⟨Fin.cons (r 0 + 1) (Fin.tail r),?_⟩
      cases d with
      | zero => simp [spell,List.replicate_succ]
      | succ d => simp [spell,segment,List.replicate_succ]

theorem dictionary (d k : ℕ) : Set.BijOn (spell d) (runs d k) (language d k) := by
  refine ⟨?_,(spell_injective d).injOn,?_⟩
  · exact fun r hr => ⟨(counts d r).1,(counts d r).2.trans hr⟩
  · rintro w ⟨h₁,h₂⟩
    obtain ⟨r,rfl⟩ := spell_onto w d h₁
    exact ⟨r,(counts d r).2.symm.trans h₂,rfl⟩

#print axioms dictionary
end FieldTarget.CylinderThesis.Ellipse.Corners.Census.Spelling
