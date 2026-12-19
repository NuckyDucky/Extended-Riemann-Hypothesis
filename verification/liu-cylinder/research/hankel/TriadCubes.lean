import MemeTriad

/-!
For the principal and nonprincipal binary quadratic forms of discriminant
-23, construct the two integer coordinates of a norm cube. The same
cubic at p=2 produces every turn triple by a quadratic change of variable.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.ThreeForms

section Cubes
variable {K : Type*} [CommRing K]

def split (x y : K) := x^2+x*y+6*y^2
def splitA (x y : K) := 2*x^3+3*x^2*y-33*x*y^2-17*y^3
def splitB (x y : K) := 3*x^2*y+3*x*y^2-5*y^3
def turn (x y : K) := 2*x^2+x*y+3*y^2
def turnA (x y : K) := 3*x^3-15*x^2*y-21*x*y^2+4*y^3
def turnB (x y : K) := x^3+3*x^2*y-3*x*y^2-2*y^3
def tr (p A t : K) := t^3-3*p*t-A
def ink (p A X : K) := X*(X-3*p)^2-A^2
def base (r : K) := r^3-6*r-3
def linear (x y r : K) := (x+y)*r+y*(4-r^2)

theorem principal_cube (x y : K) :
    splitA x y ^2 + 23*splitB x y ^2 = 4*split x y ^ 3 := by
  unfold splitA splitB split
  ring

theorem turn_cube (x y : K) :
    turnA x y ^2 + 23*turnB x y ^2 = 4*turn x y ^ 3 := by
  unfold turnA turnB turn
  ring

theorem discriminant (p A B : K) (h : A^2 + 23*B^2 = 4*p^3) :
    4*(3*p)^3 - 27*A^2 = 69*(3*B)^2 := by linear_combination -27*h

theorem square_trace (p A t : K) :
    ink p A (t^2) = tr p A t * (tr p A t+2*A) := by unfold ink tr; ring

theorem principal_root (x y : K) :
    tr (split x y) (splitA x y) (2*x+y) = 0 := by
  unfold tr split splitA
  ring

theorem split_ink (x y : K) : ink (split x y) (splitA x y) ((2*x+y)^2) = 0 := by
  rw [square_trace,principal_root,zero_mul]

theorem turn_root (x y r : K) (hr : base r = 0) :
    tr (turn x y) (turnA x y) (linear x y r) = 0 := by
  have h3 : r^3 = 6*r+3 := by unfold base at hr; linear_combination hr
  have h4 : r^4 = 6*r^2+3*r := by linear_combination r*h3
  have h5 : r^5 = 3*r^2+36*r+18 := by linear_combination r*h4+6*h3
  have h6 : r^6 = 36*r^2+36*r+9 := by linear_combination r*h5+3*h3
  unfold tr turn turnA linear
  linear_combination -y^3*h6+3*(x+y)*y^2*h5+
    (12*y^3-3*(x+y)^2*y)*h4+((x+y)^3-24*(x+y)*y^2)*h3

theorem turn_ink (x y r : K) (hr : base r = 0) :
    ink (turn x y) (turnA x y) ((linear x y r)^2) = 0 := by
  rw [square_trace,turn_root x y r hr,zero_mul]

def c (x y : K) := -4*(x+y)^2*y+6*(x+y)*y^2-8*y^3
def h (x y : K) := (x+y)^2-2*y^2
def back (x y t : K) := y*t^2+h x y*t+c x y

theorem back_linear (x y r : K) (hr : base r = 0) :
    back x y (linear x y r) = turnB x y * r := by
  unfold base at hr
  unfold back h c linear turnB
  linear_combination (y^3*r-2*y^2*(x+y))*hr

theorem back_cubic (x y t : K) (ht : tr (turn x y) (turnA x y) t = 0) :
    (back x y t)^3 - 6*(turnB x y)^2*back x y t - 3*(turnB x y)^3 = 0 := by
  let q := y^3*t^3 + 3*y^2*h x y*t^2 +
    (3*y^2*c x y+3*y*(h x y)^2+3*turn x y*y^3)*t +
    ((h x y)^3+6*y*h x y*c x y+9*turn x y*y^2*h x y+turnA x y*y^3)
  have hq :
      (back x y t)^3 - 6*(turnB x y)^2*back x y t - 3*(turnB x y)^3 =
      q * tr (turn x y) (turnA x y) t := by
    unfold q back h c tr turn turnA turnB
    ring
  rw [hq,ht,mul_zero]

end Cubes
end FieldTarget.CylinderThesis.ThreeForms
