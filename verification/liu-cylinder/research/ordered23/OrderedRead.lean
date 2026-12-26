import CyclicPlane
/-! Retain the ordered component that a real two-factor trace erases.
The normal belongs to the moving frame. Reversing its sign reverses the reading. -/
namespace Plane23
open PF
open scoped Quaternion
variable {A : Type*} [CommRing A]

def normal (A : Type*) [CommRing A] : ℍ[A] := ⟨0,1,1,1⟩
def turn (a b c x y z : A) := a*y+b*z+c*x-b*x-c*y-a*z

theorem recover (a b c : A) :
    let t := a+b+c
    let f := frame a b c
    t+f.imI-f.imJ = 3*a ∧ t+f.imJ-f.imK = 3*b ∧ t+f.imK-f.imI = 3*c := by
  simp only [frame]; exact ⟨by ring,by ring,by ring⟩

theorem remembers (a b c x y z : A) :
    (frame a b c * frame x y z).re = (frame x y z * frame a b c).re ∧
    (frame a b c * frame x y z * normal A).re = -3*turn a b c x y z ∧
    (frame x y z * frame a b c * normal A).re = 3*turn a b c x y z := by
  refine ⟨?_,?_,?_⟩ <;> simp [frame,normal,turn] <;> ring

theorem directions {a b c : A} (h : Triple a b c) :
    turn a b c c a b = 3 ∧ turn a b c b c a = -3 ∧
    (frame a b c * frame c a b * normal A).re = -9 ∧
    (frame a b c * frame b c a * normal A).re = 9 := by
  have e : energy a b c = 3 := by
    unfold energy
    linear_combination (a+b+c)*h.sum - 3*h.pairs
  have d : turn a b c c a b = 3 := by unfold turn; unfold energy at e; linear_combination e
  have f : turn a b c b c a = -3 := by unfold turn; unfold energy at e; linear_combination -e
  rw [(remembers a b c c a b).2.1,(remembers a b c b c a).2.1,d,f]
  exact ⟨rfl,rfl,by ring,by ring⟩

def coeff : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | n+3 => coeff (n+1)+coeff n

theorem ordered_power {a b c : A} (h : Triple a b c) (n : ℕ) :
    turn a b c (a^n) (b^n) (c^n) = (a-b)*(b-c)*(c-a)*(coeff n:A) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 | 1 | 2 => norm_num [turn,coeff]; ring
    | n+3 =>
      rw [coeff,Nat.cast_add,mul_add,← ih (n+1) (by omega),← ih n (by omega)]
      rw [pow_add a n 3,pow_add b n 3,pow_add c n 3,h.roots.1,h.roots.2.1,h.roots.2.2]
      unfold turn
      ring

theorem turns_separate {a b c : A} (h : Triple a b c) (h18 : (18:A) ≠ 0) :
    (frame a b c * frame c a b).re = (frame a b c * frame b c a).re ∧
    (frame a b c * frame c a b * normal A).re ≠
      (frame a b c * frame b c a * normal A).re := by
  refine ⟨by simp [frame]; ring,?_⟩
  rw [(directions h).2.2.1,(directions h).2.2.2]
  intro e
  exact h18 (by linear_combination -e)

open MovingFamily in
theorem motivating_example :
    (i+j-k)*(j-k)*(k+i) = (⟨-1,-1,1,-3⟩ : ℍ[ℝ]) ∧
    ((i+j-k)*(j-k)*(k+i))^2 ≠ -1 := by
  have e : (i+j-k)*(j-k)*(k+i) = (⟨-1,-1,1,-3⟩ : ℍ[ℝ]) := by
    apply Quaternion.ext <;> norm_num [i,j,k]
  refine ⟨e,?_⟩
  rw [e]
  intro u
  have t := congrArg (fun q : ℍ[ℝ] => q.re) u
  norm_num [sq] at t
end Plane23
