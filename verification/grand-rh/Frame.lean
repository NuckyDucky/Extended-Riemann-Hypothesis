import CyclicPlane
/- Nick's moving family (Family, PerrinFrame, CyclicPlane), extended to a
   determinant-one rotation. Left multiplication and conjugation differ. -/
noncomputable section
open Matrix
open scoped Quaternion
open MovingFamily Plane23
namespace DeltaFrame
local notation "Q" => ℍ[ℝ]
local instance : DecidableEq (Fin 2) := instDecidableEqFin 2
def rotor (x y : ℝ) : Q := ⟨x,y,y,y⟩
def vector (a b : ℝ) : Q := ⟨0,a,b,-a-b⟩

theorem realize (t : ℝ) (ht : |t| ≤ 2) :
    ∃ x y : ℝ, 2*x = t ∧ x^2 + 3*y^2 = 1 := by
  refine ⟨t/2,Real.sqrt ((1-(t/2)^2)/3),by ring,?_⟩
  rw [Real.sq_sqrt (by nlinarith [sq_abs t,abs_nonneg t])]
  ring

theorem action (x y a b : ℝ) :
    rotor x y * vector a b =
      vector ((plane x (-y) y *ᵥ ![a,b]) 0) ((plane x (-y) y *ᵥ ![a,b]) 1) := by
  apply Quaternion.ext <;>
    simp [plane,rotor,vector,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] <;> ring

theorem equivariant (x y : ℝ) (q : Q) :
    R (rotor x y * q) = rotor x y * R q ∧
    C (rotor x y * q) = rotor x (-y) * C q := by
  rw [(products _ _).1,(products (rotor x y) q).2]; exact ⟨rfl,rfl⟩

theorem probes (x y : ℝ) (unit : x^2+3*y^2=1) :
    (plane x (-y) y).det = 1 ∧
    (plane (x-1) (-y) y).det = 2-2*x ∧
    (plane x (-y-1) y).det - (plane x (-y) (y-1)).det = 6*y := by
  simp only [(factor _ _ _).2,energy]
  refine ⟨?_,?_,?_⟩
  · linear_combination unit
  · linear_combination unit
  · ring

theorem euler (x y t : ℝ) (unit : x^2+3*y^2=1) :
    (plane (1-t*x) (t*y) (-t*y)).det = 1-2*x*t+t^2 := by
  rw [(factor _ _ _).2, energy]
  linear_combination t^2 * unit

theorem read (q : Q) : score (fun v => q*v) = 2*q.re := by
  simp [score,u,v,w,i,j,k]; ring

theorem powers (x y : ℝ) (unit : x^2+3*y^2=1) (n : ℕ) :
    score (fun v => (rotor x y)^n * v) =
    (Polynomial.Chebyshev.C ℝ n).eval (2*x) := by
  rw [read]
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp [rotor]
  | more n ih jh =>
    have quad : rotor x y ^ 2 = (2*x) • rotor x y - 1 := by
      apply Quaternion.ext <;> simp [rotor,pow_two] <;> first | ring1 | linear_combination -unit
    rw [Nat.cast_add, Nat.cast_ofNat, Polynomial.Chebyshev.C_add_two, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_X, ← ih]
    rw [Nat.cast_succ] at jh
    rw [← jh, pow_add, quad, mul_sub, mul_smul_comm, ← pow_succ, mul_one]
    simp; ring

#print axioms realize
#print axioms action
#print axioms equivariant
#print axioms probes
#print axioms euler
#print axioms read
#print axioms powers
end DeltaFrame
