import EllipseInert
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.LinearCombination

/- Exact complex coordinates on the two discriminant -23 lattices. -/
noncomputable section
namespace PrimeOrb.Quarter31
open FieldTarget.CylinderThesis.Ellipse Complex
open scoped Classical
set_option maxHeartbeats 1000000

def s : ℂ := I * (Real.sqrt 23 : ℂ)
def j : ℂ := (1 + I * (Real.sqrt 3 : ℂ))/2
def z0 (v : Grid) : ℂ := 2*(v.1:ℂ)+v.2 + s*v.2
def z1 (v : Grid) : ℂ := 4*(v.1:ℂ)+v.2 + s*v.2
def direction (z : ℂ) : ℂ := z / (‖z‖:ℂ)

theorem s_sq : s^2 = -23 := by
  rw [s,mul_pow,I_sq,← ofReal_pow,Real.sq_sqrt (by norm_num)]
  norm_num

theorem j_eq : j^2-j+1=0 := by
  have h : (I * (Real.sqrt 3 : ℂ))^2 = -3 := by
    rw [mul_pow,I_sq,← ofReal_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  unfold j
  linear_combination h/4

theorem j_cube : j^3 = -1 := by linear_combination (j+1)*j_eq

theorem bridge : s = (Real.sqrt (23/3):ℂ)*(j-j⁻¹) := by
  have hin : j⁻¹ = 1-j := inv_eq_of_mul_eq_one_right (by linear_combination -j_eq)
  have hp : (0:ℝ) < Real.sqrt 3 := by positivity
  rw [hin,s,j,Real.sqrt_div (by norm_num),ofReal_div]
  have h : (Real.sqrt 3:ℂ) ≠ 0 := ofReal_ne_zero.mpr hp.ne'
  field_simp
  ring

theorem move0 (v : Grid) : z0 (rootA v) = s*z0 v := by
  simp only [z0,rootA]
  push_cast
  linear_combination -(v.2:ℂ)*s_sq

theorem move1 (v : Grid) : z1 (rootB v) = s*z1 v := by
  simp only [z1,rootB]
  push_cast
  linear_combination -(v.2:ℂ)*s_sq

theorem squares (v : Grid) :
    rootA (rootA v) = (-23*v.1,-23*v.2) ∧ rootB (rootB v) = (-23*v.1,-23*v.2) := by
  constructor <;> ext <;> simp only [rootA,rootB] <;> ring

theorem phase (z : ℂ) : direction (s*z) = I * direction z := by
  have hr : ‖s‖ = Real.sqrt 23 := by
    rw [s,norm_mul,norm_I,norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),one_mul]
  have hp : (0:ℝ) < Real.sqrt 23 := by positivity
  have h : (Real.sqrt 23:ℂ) ≠ 0 := ofReal_ne_zero.mpr hp.ne'
  unfold direction
  rw [norm_mul,hr,ofReal_mul,s,mul_assoc,mul_div_assoc I,mul_div_mul_left _ _ h]

theorem moments {Q : Grid → ℤ} {f : Grid → Grid} {z : Grid → ℂ}
    (finite : ∀ n, (shell Q n).Finite) (inj : Function.Injective f)
    (image : ∀ n, f '' shell Q n = shell Q (23*n))
    (action : ∀ v, z (f v) = s*z v) (n : ℤ) (k : ℕ) :
    (∑ v ∈ (finite (23*n)).toFinset, direction (z v)^k) =
      I^k * ∑ v ∈ (finite n).toFinset, direction (z v)^k := by
  have e : (finite (23*n)).toFinset = (finite n).toFinset.image f := by
    ext v
    simp only [Set.Finite.mem_toFinset,Finset.mem_image]
    exact (show v ∈ shell Q (23*n) ↔ v ∈ f '' shell Q n by rw [image n])
  rw [e,Finset.sum_image inj.injOn,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun v _ => by rw [action,phase,mul_pow])

def M0 (n : ℤ) (k : ℕ) := ∑ v ∈ (finA n).toFinset, direction (z0 v)^k
def M1 (n : ℤ) (k : ℕ) := ∑ v ∈ (finB n).toFinset, direction (z1 v)^k

theorem angular (n : ℤ) (k : ℕ) :
    M0 (23*n) k = I^k*M0 n k ∧ M1 (23*n) k = I^k*M1 n k :=
  ⟨moments finA inj_rootA imageA23 move0 n k,moments finB inj_rootB imageB23 move1 n k⟩

theorem even_moments (n : ℤ) (k : ℕ) :
    M0 (23*n) (2*k) = (-1)^k*M0 n (2*k) ∧
    M1 (23*n) (2*k) = (-1)^k*M1 n (2*k) := by
  simpa only [pow_mul,I_sq] using angular n (2*k)

theorem example13 : B (2,1)=13 ∧ rootB (2,1)=(-8,9) ∧ B (-8,9)=299 ∧
    direction (z1 (-8,9)) = I*direction (z1 (2,1)) := by
  have e : rootB (2,1)=(-8,9) := by decide
  refine ⟨by decide,e,by decide,?_⟩
  rw [← e,move1,phase]

#print axioms s_sq
#print axioms j_eq
#print axioms j_cube
#print axioms bridge
#print axioms move0
#print axioms move1
#print axioms squares
#print axioms phase
#print axioms angular
#print axioms even_moments
#print axioms example13
end PrimeOrb.Quarter31
end
