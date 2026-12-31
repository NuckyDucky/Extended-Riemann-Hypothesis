import Start31
import EllipseCycle
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! Alternating recovery from the two Boolean ellipse sequences.
The strict cutoff is attained at the next integer. -/
noncomputable section
namespace E31.Exclusive.Geometry
open ArithmeticFunction Finset
open FieldTarget.CylinderThesis.Ellipse

def X : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≠ 0 ∧ 0 < reps A n ∧ reps B n = 0 then 1 else 0, by simp⟩

private theorem small_A {n : ℕ} (hn : 1 < n) (hh : n < 23) (ha : 0 < reps A n) :
    n = 4 ∨ n = 6 ∨ n = 8 ∨ n = 9 ∨ n = 12 ∨ n = 16 ∨ n = 18 := by
  unfold reps at ha
  have hv := (Set.ncard_pos (finA n)).mp (by exact_mod_cast ha)
  obtain ⟨⟨x,y⟩,hxy⟩ := hv
  change x^2 + x*y + 6*y^2 = (n:ℤ) at hxy
  have hn' : (n:ℤ) < 23 := by omega
  have hy : -1 ≤ y ∧ y ≤ 1 := by
    constructor <;> by_contra! h
    · have : y ≤ -2 := by omega
      nlinarith [sq_nonneg (2*x+y)]
    · have : 2 ≤ y := by omega
      nlinarith [sq_nonneg (2*x+y)]
  have hx : -6 ≤ x ∧ x ≤ 6 := by
    constructor <;> by_contra! h
    · have : x ≤ -7 := by omega
      nlinarith [sq_nonneg (x+y),sq_nonneg y]
    · have : 7 ≤ x := by omega
      nlinarith [sq_nonneg (x+y),sq_nonneg y]
  obtain ⟨hy₁,hy₂⟩ := hy
  obtain ⟨hx₁,hx₂⟩ := hx
  interval_cases y <;> interval_cases x <;> norm_num at hxy <;> omega

private theorem B_pos {n : ℕ} (x y : ℤ) (h : B (x,y) = n) : 0 < reps B n := by
  have h' : (x,y) ∈ shell B n := h
  unfold reps
  exact_mod_cast (Set.ncard_pos (finB n)).mpr (Set.nonempty_of_mem h')

theorem first_X {n : ℕ} (hn : 1 < n) (hh : n < 23) : X n = 0 := by
  change (if n ≠ 0 ∧ 0 < reps A n ∧ reps B n = 0 then 1 else (0:ℝ)) = 0
  refine ite_eq_right ?_
  rintro ⟨_,ha,hb⟩
  have hpos : 0 < reps B n := by
    rcases small_A hn hh ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact B_pos (-1) 1 (by decide)
    · exact B_pos 1 1 (by decide)
    · exact B_pos 2 0 (by decide)
    · exact B_pos (-2) 1 (by decide)
    · exact B_pos 0 2 (by decide)
    · exact B_pos 1 2 (by decide)
    · exact B_pos 3 0 (by decide)
  omega

theorem A_two : reps A (2:ℕ) = 0 := by
  have h : ¬0 < reps A (2:ℕ) := fun hz => by
    have := small_A (n:=2) (by decide) (by decide) hz
    omega
  unfold reps at *
  omega

theorem X_low {n : ℕ} (hn : n = 1 ∨ n = 23) : X n = 1 := by
  have hp : 0 < reps A n := by
    unfold reps
    suffices (shell A n).Nonempty by exact_mod_cast (Set.ncard_pos (finA n)).mpr this
    rcases hn with rfl|rfl
    · exact ⟨(1,0),show A (1,0) = (1:ℕ) by decide⟩
    · exact ⟨(-1,2),show A (-1,2) = (23:ℕ) by decide⟩
  have hB : reps B n = 0 := by
    by_contra h
    have hb : 0 < (shell B n).ncard := by unfold reps at h; omega
    obtain ⟨⟨x,y⟩,hxy⟩ := (Set.ncard_pos (finB n)).mp hb
    change 2*x^2 + x*y + 3*y^2 = (n:ℤ) at hxy
    have hn' : (n:ℤ) ≤ 23 := by omega
    have hy : -2 ≤ y ∧ y ≤ 2 := by
      constructor <;> by_contra! ha
      · have : y ≤ -3 := by omega
        nlinarith [sq_nonneg (4*x+y)]
      · have : 3 ≤ y := by omega
        nlinarith [sq_nonneg (4*x+y)]
    have hx : -3 ≤ x ∧ x ≤ 3 := by
      constructor <;> by_contra! ha
      · have : x ≤ -4 := by omega
        nlinarith [sq_nonneg (6*y+x)]
      · have : 4 ≤ x := by omega
        nlinarith [sq_nonneg (6*y+x)]
    obtain ⟨hy₁,hy₂⟩ := hy
    obtain ⟨hx₁,hx₂⟩ := hx
    interval_cases y <;> interval_cases x <;> norm_num at hxy <;> omega
  have hne : n ≠ 0 := by omega
  simp [X,hne,hp,hB]

theorem X_one : X 1 = 1 := X_low (Or.inl rfl)
theorem X_23 : X 23 = 1 := X_low (Or.inr rfl)
def U : ArithmeticFunction ℝ := X - 1

theorem U_starts : Starts U 23 := by
  have hU (n : ℕ) : U n = if n = 1 then 0 else X n := by
    change X n - (1 : ArithmeticFunction ℝ) n = _
    by_cases h : n = 1
    · simp [h, X_one]
    · simp [h, one_apply_ne h]
  constructor
  · intro n
    rw [hU]
    split
    · exact le_rfl
    unfold X
    rw [ArithmeticFunction.coe_mk]
    split <;> norm_num
  · intro n hn
    rw [hU]
    split
    · rfl
    by_cases h : n = 0
    · simp [h]
    exact first_X (by omega) hn
  · rw [hU, ite_eq_right (by decide), X_23]

#print axioms first_X
#print axioms A_two
#print axioms X_low
#print axioms U_starts
end E31.Exclusive.Geometry

