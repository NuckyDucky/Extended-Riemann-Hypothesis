import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Diagonal
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Pointwise class multipliers transported into the three channel basis.
Every letter carries a denominator-clearing factor 6. -/
namespace FieldTarget.PrimePairs.ClassLetters
abbrev Mat := Matrix (Fin 3) (Fin 3) ℤ
def U : Mat := !![1,1,1; 1,-1,1; -2,0,1]
def V : Mat := !![1,1,-2; 3,-3,0; 2,2,2]
def letter (f : Fin 3 → ℤ) := U * Matrix.diagonal f * V

theorem inverse_pair : U*V = (6:ℤ) • (1:Mat) ∧ V*U = (6:ℤ) • (1:Mat) := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [U,V,Matrix.mul_apply,Fin.sum_univ_succ]

theorem product (f g : Fin 3 → ℤ) :
    letter f * letter g = (6:ℤ) • letter (f*g) := by
  unfold letter
  rw [← mul_assoc,← mul_assoc, mul_assoc (U * _) V U, inverse_pair.2, mul_smul_comm,
    mul_one, smul_mul_assoc, smul_mul_assoc, mul_assoc U, Matrix.diagonal_mul_diagonal]
  rfl

theorem commute (f g : Fin 3 → ℤ) : Commute (letter f) (letter g) := by
  show letter f * letter g = letter g * letter f
  rw [product,product,mul_comm f g]

theorem idempotent_scaled (f : Fin 3 → ℤ) (hf : ∀ i, f i = 0 ∨ f i = 1) :
    letter f * letter f = (6:ℤ) • letter f := by
  have h : f*f = f := by
    funext i
    rcases hf i with h|h <;> simp [h]
  rw [product,h]

end FieldTarget.PrimePairs.ClassLetters

#print axioms FieldTarget.PrimePairs.ClassLetters.inverse_pair
#print axioms FieldTarget.PrimePairs.ClassLetters.product
#print axioms FieldTarget.PrimePairs.ClassLetters.commute
#print axioms FieldTarget.PrimePairs.ClassLetters.idempotent_scaled
