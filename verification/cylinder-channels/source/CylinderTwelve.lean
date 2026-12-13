import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/- The product index is in residue-major order, then identity, swap, turn. -/
namespace CylinderBand.Twelve
open Matrix
open scoped Kronecker
noncomputable section

abbrev Idx := Fin 4 × Fin 3
def Q : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1,1,1,-1; 1,-1,1,1; 1,1,-1,1; 1,-1,-1,-1]
def A : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1,1,-2; 1,-1,0; 1,1,1]
def M : Matrix Idx Idx ℝ := Q ⊗ₖ A
def multiplicity (i : Idx) : ℝ := ![1,3,2] i.2

theorem dimension : Fintype.card Idx = 12 := by simp [Idx]

theorem q_gram : Q * Qᵀ = diagonal (fun _ => 4) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Q,Matrix.mul_apply,diagonal,Fin.sum_univ_succ]

theorem a_gram : A * Aᵀ = diagonal ![6,2,3] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [A,Matrix.mul_apply,diagonal,Fin.sum_univ_succ]

theorem gram : M * Mᵀ = diagonal (fun i : Idx => ![24,8,12] i.2) := by
  unfold M
  rw [← kroneckerMap_transpose, ← mul_kronecker_mul, q_gram, a_gram, diagonal_kronecker_diagonal]
  congr 1
  funext i
  rcases i with ⟨r,k⟩
  fin_cases k <;> norm_num

theorem normalized : (1 / 24 : ℝ) • (M * Mᵀ) =
    diagonal (fun i => 1 / multiplicity i) := by
  rw [gram]
  ext i j
  by_cases h : i = j
  · subst j
    rcases i with ⟨r,k⟩
    fin_cases k <;> norm_num [multiplicity]
  · simp [diagonal,h]

theorem row_dot (i j : Idx) :
    (∑ k, M i k * M j k)/24 = if i=j then 1/multiplicity i else 0 := by
  have h := congrArg (fun m : Matrix Idx Idx ℝ => m i j) normalized
  simpa [Matrix.mul_apply,diagonal,div_eq_mul_inv,mul_comm] using h

end
end CylinderBand.Twelve
#print axioms CylinderBand.Twelve.dimension
#print axioms CylinderBand.Twelve.q_gram
#print axioms CylinderBand.Twelve.a_gram
#print axioms CylinderBand.Twelve.gram
#print axioms CylinderBand.Twelve.normalized
#print axioms CylinderBand.Twelve.row_dot
