import Family

/-! Collective correlation on the cubic X³-X-1. The initial values 3,0,2 give
the Perrin numbers. The frame uses the same u,v,w as MovingFamily in Family.lean.
All identities are integral so they survive reduction including characteristic 2. -/
namespace PF
open scoped Quaternion
def per : ℕ → ℕ
  | 0 => 3
  | 1 => 0
  | 2 => 2
  | n+3 => per (n+1) + per n
def mult (n : ℕ) := per (n+1) + 1
variable {A : Type*} [CommRing A]

structure Triple (x y z : A) : Prop where
  sum : x+y+z=0
  pairs : x*y+x*z+y*z= -1
  prod : x*y*z=1

variable {x y z : A}
theorem Triple.factor (h : Triple x y z) (a : A) :
    (a-x)*(a-y)*(a-z) = a^3-a-1 := by
  linear_combination -a^2*h.sum + a*h.pairs - h.prod

theorem Triple.roots (h : Triple x y z) :
    x^3 = x+1 ∧ y^3 = y+1 ∧ z^3 = z+1 := by
  have a := h.factor x
  have b := h.factor y
  have c := h.factor z
  simp only [sub_self, zero_mul, mul_zero] at a b c
  exact ⟨by linear_combination -a,by linear_combination -b,by linear_combination -c⟩

theorem powers (h : Triple x y z) (n : ℕ) :
    (per n : A) = x^n+y^n+z^n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => norm_num [per]
    | 1 => simpa [per] using h.sum.symm
    | 2 =>
      rw [per,Nat.cast_ofNat]
      linear_combination -(x+y+z)*h.sum + 2*h.pairs
    | n+3 =>
      rw [per,Nat.cast_add,ih (n+1) (by omega),ih n (by omega)]
      obtain ⟨a,b,c⟩ := h.roots
      rw [pow_add x n 3,pow_add y n 3,pow_add z n 3,a,b,c]
      ring

/-- x u + y v + z w with u=i-j, v=j-k, w=k-i. -/
def frame (x y z : A) : ℍ[A] := ⟨0,x-z,y-x,z-y⟩

theorem original (x y z : ℝ) :
    frame x y z = x • MovingFamily.u + y • MovingFamily.v + z • MovingFamily.w := by
  apply Quaternion.ext <;> simp [frame,MovingFamily.u,MovingFamily.v,MovingFamily.w,
    MovingFamily.i,MovingFamily.j,MovingFamily.k] <;> ring

theorem correlation (h : Triple x y z) (n : ℕ) :
    3 * (mult n : A) = 3 - (frame x y z * frame (x^n) (y^n) (z^n)).re := by
  rw [mult,Nat.cast_add,Nat.cast_one,powers h]
  simp only [frame, Quaternion.re_mul]
  change 3*(x^(n+1)+y^(n+1)+z^(n+1)+1) =
    3-(0*0-(x-z)*(x^n-z^n)-(y-x)*(y^n-x^n)-(z-y)*(z^n-y^n))
  linear_combination (x^n+y^n+z^n)*h.sum

theorem trace (h : Triple x y z) (n : ℕ) :
    (mult n : A) = x*x^n+y*y^n+z*z^n+1 := by
  rw [mult,Nat.cast_add,Nat.cast_one,powers h]
  ring

theorem pos (n : ℕ) : 0 < mult n := Nat.succ_pos _
#print axioms correlation
#print axioms trace
end PF
