import EllipseHelix
import EllipseTriple
import Mathlib.Tactic

/-!
One quaternion for the independent two and three directions. Each of the
two planar observations uses the existing helix convention. The fourth
coordinate records the observation after both steps.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Spin
open PrimeHorn FieldTarget.Spire
open Triad (s ss)

def encode (x y z h : ℝ) : H :=
  ⟨3*x, s*(x+2*y), s*(x+2*z), x+2*y+2*z+4*h⟩

def read (n : ℤ) := encode (d n) (d (2*n)) (d (3*n)) (d (6*n))

def l : H := ⟨-1/2,-s/2,0,0⟩
def r : H := ⟨-1/2,0,-s/2,0⟩

theorem rotate_left (x y z h : ℝ) :
    encode y (-x-y) h (-z-h) = l * encode x y z h := by
  apply Quaternion.ext <;> simp [encode,l]
  · linear_combination -(x+2*y)/2 * ss
  · ring
  · ring
  · linear_combination (x+2*z)/2 * ss

theorem rotate_right (x y z h : ℝ) :
    encode z h (-x-z) (-y-h) = encode x y z h * r := by
  apply Quaternion.ext <;> simp [encode,r]
  · linear_combination -(x+2*z)/2 * ss
  · ring
  · ring
  · linear_combination (x+2*y)/2 * ss

theorem two (n : ℤ) : read (2*n) = l * read n := by
  have hx := real_three (by decide) two_balance n
  have hz := real_three (by decide) two_balance (3*n)
  rw [show (2:ℤ)^2*n = 2*(2*n) by ring] at hx
  rw [show (2:ℤ)*(3*n) = 6*n by ring,show (2:ℤ)^2*(3*n) = 6*(2*n) by ring] at hz
  rw [read,read,show 3*(2*n) = 6*n by ring,
    show d (2*(2*n)) = -d n - d (2*n) by linarith,
    show d (6*(2*n)) = -d (3*n) - d (6*n) by linarith,rotate_left]

theorem three (n : ℤ) : read (3*n) = read n * r := by
  have hx := real_three (by decide) three_balance n
  have hy := real_three (by decide) three_balance (2*n)
  rw [show (3:ℤ)^2*n = 3*(3*n) by ring] at hx
  rw [show (3:ℤ)*(2*n) = 6*n by ring,show (3:ℤ)^2*(2*n) = 6*(3*n) by ring] at hy
  rw [read,read,show 2*(3*n) = 6*n by ring,
    show d (3*(3*n)) = -d n - d (3*n) by linarith,
    show d (6*(3*n)) = -d (2*n) - d (6*n) by linarith,rotate_right]

theorem grid (n : ℤ) (i j : ℕ) :
    read (2^i*(3^j*n)) = l^i * read n * r^j := by
  induction i with
  | zero =>
    simp only [pow_zero,one_mul]
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ',mul_assoc,three,ih,pow_succ,mul_assoc]
  | succ i ih => rw [pow_succ',mul_assoc,two,ih,pow_succ',mul_assoc,mul_assoc,mul_assoc]

theorem rotor_order : l^3 = 1 ∧ r^3 = 1 ∧
    l*r - r*l = (⟨0,0,0,3/2⟩ : H) := by
  refine ⟨?_,?_,?_⟩ <;> apply Quaternion.ext <;> simp [l,r,pow_succ]
  all_goals ring_nf
  all_goals simp only [show s^3 = 3*s by rw [pow_succ,ss],ss]
  all_goals ring

theorem views (n : ℤ) :
    (⟨(read n).re,(read n).imI⟩ : ℂ) = 3 * clockwise * axial 2 n ∧
    (⟨(read n).re,(read n).imJ⟩ : ℂ) = 3 * clockwise * axial 3 n := by
  have h (q : ℤ) (hq : q ≠ 0) (hb : Balance q) :
      (⟨3*d n,s*(d n + 2*d (q*n))⟩ : ℂ) = 3 * clockwise * axial q n := by
    have eq := real_three hq hb n
    have hs : s ≠ 0 := by intro he; have := ss; rw [he] at this; norm_num at this
    have hh : Real.sqrt 3 = s := rfl
    apply Complex.ext <;> simp [axial,scalarPhase,clockwise,hh]
    all_goals field_simp
    all_goals rw [show d (q^2*n) = -d n - d (q*n) by linarith]
    all_goals ring_nf
    rw [ss]
    ring
  exact ⟨h 2 (by decide) two_balance,h 3 (by decide) three_balance⟩

theorem inverse (n : ℤ) :
    (read n).re = 3*d n ∧
    s*(read n).imI - (read n).re = 6*d (2*n) ∧
    s*(read n).imJ - (read n).re = 6*d (3*n) ∧
    3*(read n).imK - s*((read n).imI+(read n).imJ) + (read n).re = 12*d (6*n) := by
  simp only [read,encode]
  refine ⟨trivial,?_,?_,?_⟩
  · linear_combination (d n+2*d (2*n))*ss
  · linear_combination (d n+2*d (3*n))*ss
  · linear_combination -(2*d n+2*d (2*n)+2*d (3*n))*ss

#print axioms two
#print axioms three
#print axioms grid
#print axioms rotor_order
#print axioms views
#print axioms inverse
end FieldTarget.CylinderThesis.Ellipse.Spin
