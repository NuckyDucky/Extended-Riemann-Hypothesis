import EllipseMixed
import EllipseLens
import PaintSecond

/-!
The old dual-quaternion paint acts directly on the arithmetic sequence
k ↦ A(216^k n). Its three coefficients, from constant to quadratic,
are the second difference, first difference and value, respectively.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse
open FieldTarget.Spire FieldTarget.Spire.Second

def jump (n : ℤ) := reps A (216*n) - reps A n
def acceleration (n : ℤ) := jump (216*n) - jump n
def countJet (n : ℤ) : FieldTarget.Spire.Second.R := jet (acceleration n) (jump n) (reps A n)

theorem acceleration_eq (n : ℤ) : acceleration n = 6 * mixedRise n := by
  unfold acceleration jump
  linarith only [diagonal_second n]

theorem acceleration_return (n : ℤ) : acceleration (216*n) = acceleration n := by
  rw [acceleration_eq,acceleration_eq,(step216 n).1]

theorem jet_step (n : ℤ) : countJet (216*n) = countJet n * stroke 1 := by
  rw [countJet,countJet,stroke_eq,jet_mul,acceleration_return,jet_inj]
  have hl : jump (216*n) = acceleration n + jump n := by unfold acceleration;omega
  have hr : reps A (216*n) = jump n + reps A n := by unfold jump;omega
  simp only [hl,hr,Int.cast_add,mul_one,mul_zero,zero_add,and_self]

theorem jet_iter (n : ℤ) (k : ℕ) :
    countJet (216^k*n) = countJet n * (stroke 1)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ' (216:ℤ),mul_assoc,jet_step,ih,pow_succ,mul_assoc]

theorem second_mark (n : ℤ) :
    countJet n * w^2 = jet 0 0 (acceleration n) := by
  rw [countJet,w_sq,jet_mul]
  simp

theorem opposite_read (n : ℤ) :
    countJet n * stroke I * stroke (-I) =
      jet (acceleration n) (jump n) (reps A n + (acceleration n:Quaternion ℝ)) := by
  rw [mul_assoc,opposite,mul_add,mul_one,second_mark,countJet,jet_add]
  simp

theorem two_mark_value (n : ℤ) :
    countJet n * stroke I * stroke (-I) - countJet n = countJet n * w^2 := by
  rw [mul_assoc,opposite,mul_add,mul_one,add_sub_cancel_left]

theorem mark_order_three (n : ℤ) :
    countJet n * w^3 = 0 ∧ (countJet n * w^2 = 0 ↔ mixedRise n = 0) := by
  rw [w_cube,mul_zero,second_mark]
  constructor
  · rfl
  · rw [← jet_zero,jet_inj]
    constructor
    · intro h
      have he := congrArg QuaternionAlgebra.re h.2.2
      simp only [Quaternion.re_intCast,Quaternion.re_zero] at he
      have ha : acceleration n = 0 := by exact_mod_cast he
      rw [acceleration_eq] at ha
      omega
    · intro h
      simp [acceleration_eq,h]

theorem example_order_three :
    countJet 1 * w^3 = 0 ∧ countJet 1 * w^2 ≠ 0 ∧ acceleration 1 = 12 := by
  obtain ⟨h,h'⟩ := mark_order_three 1
  have he : mixedRise 1 = 2 := (mixed_away (by decide) (by decide)).1.trans one_read.2
  rw [ne_eq,h',acceleration_eq,he]
  exact ⟨h,by decide,by decide⟩

#print axioms acceleration_eq
#print axioms jet_step
#print axioms jet_iter
#print axioms opposite_read
#print axioms two_mark_value
#print axioms mark_order_three
#print axioms example_order_three
end FieldTarget.CylinderThesis.Ellipse
