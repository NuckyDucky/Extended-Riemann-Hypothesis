import Mathlib.Algebra.Quaternion
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace PrimeOrb.QuatPlane31
noncomputable section
open scoped Quaternion ComplexConjugate
open Matrix

def H (a b : ℂ) : ℍ[ℝ] := ⟨a.re,a.im,b.re,b.im⟩
def J : ℍ[ℝ] := ⟨0,0,1,0⟩
def comm (q : ℍ[ℝ]) := (q*J - J*q).imK

def act (a b : ℂ) : ℂ →ₗ[ℝ] ℂ where
  toFun z := a*z+b*conj z
  map_add' x y := by simp only [map_add,mul_add]; ring
  map_smul' c z := by simp [Complex.real_smul]; ring

def T (a b : ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![a.re+b.re,b.im-a.im; a.im+b.im,a.re-b.re]

theorem coordinates (a b z : ℂ) :
    T a b *ᵥ ![z.re,z.im] = ![(act a b z).re,(act a b z).im] := by
  funext i
  fin_cases i <;> simp [T,act,Matrix.mulVec,dotProduct,Fin.sum_univ_two] <;> ring

theorem compose (a b c d z : ℂ) :
    act a b (act c d z) = act (a*c+b*conj d) (a*d+b*conj c) z := by
  simp [act]
  ring

theorem product_defect (a b c d : ℂ) :
    H (a*c+b*conj d) (a*d+b*conj c) - H a b * H c d = H (2*b*conj d) 0 := by
  ext <;> simp [H] <;> ring

theorem norm (a b : ℂ) :
    Quaternion.normSq (H a b) = Complex.normSq a + Complex.normSq b := by
  simp [Quaternion.normSq_def',H,Complex.normSq_apply]
  ring

theorem ordered (q : ℍ[ℝ]) : comm q = 2*q.imI := by
  simp [comm,J]
  ring

theorem trace (a b : ℂ) : (T a b).trace = 2*(H a b).re := by
  simp [T,H,Matrix.trace_fin_two]
  ring

theorem turn (a b : ℂ) : 2-((T a b)^2).trace =
    4*(H a b).imI^2 + 2*(1-Quaternion.normSq (H a b)) := by
  simp [T,H,Matrix.trace_fin_two,pow_two,
    Quaternion.normSq_def']
  ring

theorem read (a b : ℂ) : ((T a b).trace,2-((T a b)^2).trace) =
    (2*(H a b).re,(comm (H a b))^2 + 2*(1-Quaternion.normSq (H a b))) := by
  rw [trace,turn,ordered]
  congr 1
  ring

def row (a b : ℂ) (μ t N C : ℝ) : Prop :=
  (T a b).trace = μ ∧ 2-((T a b)^2).trace = t ∧
  Quaternion.normSq (H a b) = N ∧ comm (H a b) = C

theorem scalar (s : ℝ) (hs : s^2 = 1) : row s 0 (2*s) 0 1 0 := by
  rw [row,trace,turn,ordered]
  norm_num [H,Quaternion.normSq_def',hs]

theorem signs : row (-1) 0 (-2) 0 1 0 ∧ row 1 0 2 0 1 0 := by
  constructor
  · simpa using scalar (-1) (by norm_num)
  · simpa using scalar 1 (by norm_num)

def j : ℂ := ⟨1/2,Real.sqrt 3/2⟩

theorem turns : row j 0 1 3 1 (Real.sqrt 3) ∧
    row (conj j) 0 1 3 1 (-Real.sqrt 3) := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  simp only [row,trace,turn,ordered,Quaternion.normSq_def']
  norm_num [H,j]
  (repeat' apply And.intro) <;> nlinarith

theorem swap (w : ℂ) (hw : Complex.normSq w = 1) : row 0 w 0 0 1 0 := by
  rw [row,trace,turn,ordered,norm,hw]
  norm_num [H]

theorem inertia (w : ℂ) (hw : Complex.normSq w = 1) :
    row (-1/2) (-w/2) (-1) 1 (1/2) 0 := by
  have hn : Quaternion.normSq (H (-1/2) (-w/2)) = 1/2 := by
    rw [norm]
    norm_num [map_div₀,hw]
  rw [row,trace,turn,ordered,hn]
  norm_num [H]
/-- The ordered product in SpinGrid31.painted, in coefficient coordinates. -/
theorem painted_pair (x y : ℂ) :
    (⟨x.re,x.im,0,0⟩ : ℍ[ℝ]) * ⟨y.re,0,y.im,0⟩ =
      H (x * (y.re:ℂ)) (x * (y.im:ℂ)) := by
  ext <;> simp [H]

#print axioms painted_pair
#print axioms coordinates
#print axioms compose
#print axioms product_defect
#print axioms norm
#print axioms ordered
#print axioms trace
#print axioms turn
#print axioms read
#print axioms scalar
#print axioms signs
#print axioms turns
#print axioms swap
#print axioms inertia
end
end PrimeOrb.QuatPlane31
