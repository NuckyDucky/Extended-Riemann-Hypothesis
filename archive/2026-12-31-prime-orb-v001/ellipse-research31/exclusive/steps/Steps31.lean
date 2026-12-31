import Geometry31
import Exclusive31
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! Alternating recovery from the two Boolean ellipse sequences.
The strict cutoff is attained at the next integer. -/
noncomputable section
namespace E31.Exclusive
open ArithmeticFunction Finset
open FieldTarget.CylinderThesis.Ellipse FieldTarget.CylinderThesis.Ellipse.Product

theorem P_two : P 2 = 1 := by
  have hb : 0 < reps B (2:ℕ) := by
    unfold reps
    suffices (shell B (2:ℕ)).Nonempty by exact_mod_cast (Set.ncard_pos (finB _)).mpr this
    exact ⟨(1,0),show B (1,0) = (2:ℕ) by decide⟩
  obtain ⟨d,p,he,_,hp,hm,ht⟩ := (only_B_split (n:=2) (by decide)).mp ⟨hb,Geometry.A_two⟩
  have heq : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
    (by rw [← he]; exact dvd_mul_left p d)
  subst p
  rw [P_apply, ite_eq_left ⟨Nat.prime_two,hm,ht⟩]

def U : ArithmeticFunction ℝ := X - 1

theorem U_starts : Starts U 23 := Geometry.U_starts

theorem P_starts : Starts P 2 := by
  constructor
  · intro n
    rw [P_apply]
    split <;> norm_num
  · intro n hn
    rw [P_apply, ite_eq_right (fun h => hn.not_ge h.1.two_le)]
  · exact P_two

def stage := General.stage U Y

theorem equation : Y - P = U * P := by
  rw [← boolean_product,U,sub_mul,one_mul]

theorem stage_error (r : ℕ) : stage r - P = (-1)^r * (U^(r+1)*P) :=
  General.stage_error equation r

theorem stage_exact {r n : ℕ} (hn : n < 2*23^(r+1)) : stage r n = P n :=
  General.stage_exact equation U_starts P_starts (by decide) (by decide) hn

theorem stage_sharp (r : ℕ) :
    stage r (2*23^(r+1)) - P (2*23^(r+1)) = (-1:ℝ)^r :=
  General.stage_sharp equation U_starts P_starts (by decide) (by decide) r

theorem stage_upper {r : ℕ} (hr : Even r) (n : ℕ) : P n ≤ stage r n :=
  General.stage_upper equation U_starts P_starts (by decide) (by decide) hr n

theorem stage_lower {r : ℕ} (hr : Odd r) (n : ℕ) : stage r n ≤ P n :=
  General.stage_lower equation U_starts P_starts (by decide) (by decide) hr n

#print axioms Geometry.first_X
#print axioms Geometry.X_23
#print axioms P_two
#print axioms U_starts
#print axioms P_starts
#print axioms stage_error
#print axioms stage_exact
#print axioms stage_sharp
#print axioms stage_upper
#print axioms stage_lower

end E31.Exclusive

