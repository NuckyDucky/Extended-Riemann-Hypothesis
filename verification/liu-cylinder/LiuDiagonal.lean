import LiuDifference
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Module

/-! On a finite group the unnormalized one-weight translation matrix is J - θI.
It preserves the difference of any two input coordinates with a fixed signed factor. -/
noncomputable section
namespace FieldTarget.LiuDiagonal
open Matrix LiuPrime

variable (G : Type) [Fintype G] [DecidableEq G]

def J : Matrix G G ℝ := Matrix.of (fun _ _ => 1)
def test := J G - theta • (1 : Matrix G G ℝ)

omit [Fintype G] in
theorem translation [Group G] (g h : G) :
    test G g h = 1 - theta * (if g⁻¹ * h = 1 then 1 else 0) := by
  simp [test,J,Matrix.one_apply,inv_mul_eq_one]

theorem read (v : G → ℝ) (g : G) :
    (test G *ᵥ v) g = (∑ h, v h) - theta * v g := by
  rw [test,sub_mulVec,smul_mulVec,one_mulVec]
  simp [J,Matrix.mulVec,dotProduct]

theorem difference (v : G → ℝ) (g h : G) :
    (test G *ᵥ v) g - (test G *ᵥ v) h = -theta * (v g - v h) := by
  rw [read,read]
  ring

theorem inverse_identity :
    test G * (J G - ((Fintype.card G : ℝ) - theta) • (1 : Matrix G G ℝ)) =
      (theta*((Fintype.card G : ℝ)-theta)) • (1 : Matrix G G ℝ) := by
  have h : J G * J G = (Fintype.card G : ℝ) • J G := by
    ext a b
    simp [J, Matrix.mul_apply]
  rw [test,sub_mul,mul_sub,mul_sub,h,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul,
    Matrix.mul_one,Matrix.one_mul,Matrix.one_mul]
  module

theorem full [Nonempty G] : (test G).rank = Fintype.card G := by
  have hc : (1:ℝ) ≤ Fintype.card G := by exact_mod_cast Fintype.card_pos (α := G)
  have hθ := LiuDifference.theta_range
  have hn : theta * ((Fintype.card G : ℝ)-theta) ≠ 0 :=
    (mul_pos hθ.1 (by linarith [hθ.2])).ne'
  apply le_antisymm (Matrix.rank_le_card_height _)
  have h := Matrix.rank_mul_le_left (test G)
    (J G - ((Fintype.card G : ℝ) - theta) • (1 : Matrix G G ℝ))
  rw [inverse_identity,Matrix.rank_smul_of_mem_nonZeroDivisors _
    (mem_nonZeroDivisors_of_ne_zero hn),Matrix.rank_one] at h
  exact h

end FieldTarget.LiuDiagonal
#print axioms FieldTarget.LiuDiagonal.full
#print axioms FieldTarget.LiuDiagonal.difference
