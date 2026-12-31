import Mathlib.Algebra.CharP.CharAndCard
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Inverse cubic resolvents at discriminant −23. No choice of a square
or cube root is needed once an ordered triple of roots is given. -/
namespace PrimeOrb.Resolvent31
variable {K : Type*} [Field K] {j w x y z : K}

def A (w x y z : K) := x + w^2*y + w*z
def B (w x y z : K) := x + w*y + w^2*z

theorem phase (hj : j^2-j+1 = 0) :
    j^3 = -1 ∧ (j^2)^2 + j^2 + 1 = 0 := by
  constructor
  · linear_combination (j+1)*hj
  · linear_combination (j^2+j+1)*hj

theorem cube (hw : w^2+w+1 = 0) : w^3 = 1 := by
  linear_combination (w-1)*hw

theorem rotate (hw : w^2+w+1 = 0) (x y z : K) :
    A w y z x = w * A w x y z ∧ B w y z x = w^2 * B w x y z := by
  unfold A B
  constructor
  · linear_combination -y * cube hw
  · linear_combination -(y+w*z) * cube hw

theorem rotate_cubes (hw : w^2+w+1 = 0) (x y z : K) :
    A w y z x ^ 3 = A w x y z ^ 3 ∧ B w y z x ^ 3 = B w x y z ^ 3 := by
  rw [(rotate hw x y z).1,(rotate hw x y z).2,mul_pow,mul_pow,← pow_mul,
    show (2:ℕ)*3 = 3*2 by decide,pow_mul,cube hw,one_pow,one_mul,one_mul]
  exact ⟨rfl,rfl⟩

theorem swap (w x y z : K) :
    A w x z y = B w x y z ∧ B w x z y = A w x y z := by
  unfold A B
  constructor <;> ring

theorem pair_sum (hw : w^2+w+1 = 0) (hs : x+y+z = 0) :
    A w x y z + B w x y z = 3*x := by
  unfold A B
  linear_combination (y+z)*hw - hs

theorem product (hw : w^2+w+1 = 0) (hs : x+y+z = 0) (hp : x*y+x*z+y*z = -1) :
    A w x y z * B w x y z = 3 := by
  unfold A B
  linear_combination (x*y+x*z+y*z)*hw + (y^2+z^2+w*y*z)*cube hw + (x+y+z)*hs - 3*hp

theorem third_sum (hw : w^2+w+1 = 0) (hs : x+y+z = 0) (hp : x*y+x*z+y*z = -1)
    (ht : x*y*z = 1) : A w x y z ^ 3 + B w x y z ^ 3 = 27 := by
  have h : x^3-x-1 = 0 := by linear_combination x^2*hs - x*hp + ht
  rw [show ∀ a b : K, a^3+b^3 = (a+b)^3-3*(a*b)*(a+b) by intros; ring,
    pair_sum hw hs,product hw hs hp]
  linear_combination 27*h

theorem difference_sq (hw : w^2+w+1 = 0) (hs : x+y+z = 0) (hp : x*y+x*z+y*z = -1)
    (ht : x*y*z = 1) : (A w x y z ^ 3 - B w x y z ^ 3)^2 = 27*23 := by
  rw [show ∀ a b : K, (a^3-b^3)^2 = (a^3+b^3)^2-4*(a*b)^3 by intros; ring,
    third_sum hw hs hp ht,product hw hs hp]
  ring

theorem recover (h3 : (3:K) ≠ 0) (hw : w^2+w+1 = 0) (hs : x+y+z = 0) :
    x = (A w x y z + B w x y z)/3 ∧
    y = (w*A w x y z + w^2*B w x y z)/3 ∧
    z = (w^2*A w x y z + w*B w x y z)/3 := by
  have hy := pair_sum hw (show y+z+x = 0 by linear_combination hs)
  have hz := pair_sum hw (show z+y+x = 0 by linear_combination hs)
  rw [(rotate hw x y z).1,(rotate hw x y z).2] at hy
  rw [(rotate hw x z y).1,(rotate hw x z y).2,(swap w x y z).1,(swap w x y z).2] at hz
  refine ⟨(eq_div_iff h3).mpr ?_,(eq_div_iff h3).mpr ?_,(eq_div_iff h3).mpr ?_⟩
  · linear_combination -pair_sum hw hs
  · linear_combination -hy
  · linear_combination -hz

theorem collision (h3 : (3:K) ≠ 0) (hw : w^2+w+1 = 0) (hs : x+y+z = 0)
    (hp : x*y+x*z+y*z = -1) (ht : x*y*z = 1) :
    A w x y z ^ 3 = B w x y z ^ 3 ↔ ringChar K = 23 := by
  have hn : (27:K) ≠ 0 := by
    rw [show (27:K) = 3^3 by ring]
    exact pow_ne_zero _ h3
  rw [← sub_eq_zero,← sq_eq_zero_iff,difference_sq hw hs hp ht,mul_eq_zero,
    or_iff_right hn,ringChar.eq_iff,CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 23)]
  norm_num

#print axioms phase
#print axioms rotate
#print axioms rotate_cubes
#print axioms swap
#print axioms pair_sum
#print axioms product
#print axioms third_sum
#print axioms difference_sq
#print axioms recover
#print axioms collision
end PrimeOrb.Resolvent31

