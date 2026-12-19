import Std

/- The exact nonnegative six-height optimization near the first onset.
   No number field, analytic input, or numerical parameters. -/
open Std Lean.Grind
namespace FirstContact
variable {R : Type} [CommRing R]

/-- Q - l E on a single parity. The first and last three heights are at opposite ends. -/
def score (a c d l x y z u v w : R) : R :=
  (a-c)*(x+y+z)*(u+v+w) - a*(x*u+y*v+z*w) -
    d*((x+y+z)*(x+y+z)+(u+v+w)*(u+v+w)) -
    l*(x*x+y*y+z*z+u*u+v*v+w*w)

theorem rotate (a c d l x y z u v w : R) :
    score a c d l x y z u v w = score a c d l y z x v w u := by
  unfold score
  grind

theorem exchange (a c d l x y z u v w : R) :
    score a c d l x y z u v w = score a c d l u v w x y z := by
  unfold score
  grind

theorem chord (a c d l x y z u v w : R) :
    (x+u) * score a c d l x y z u v w =
    x * score a c d l (x+u) y z 0 v w +
    u * score a c d l 0 y z (x+u) v w -
    (x+u)*((c-2*d-2*l)*(x*u)) := by
  unfold score
  grind

theorem one_two_identity (a c d l x v w : R) :
    -4*(d+l)*score a c d l x 0 0 0 v w =
      (2*(d+l)*x-(a-c)*(v+w))*(2*(d+l)*x-(a-c)*(v+w)) +
      (2*(d+l)*(2*d+l)-(a-c)*(a-c))*((v+w)*(v+w)) +
      (2*(d+l)*l)*((v-w)*(v-w)) := by
  unfold score
  grind

theorem witness (a c d l : R) :
    score a c d l (a-c) 0 0 0 (d+l) (d+l) =
      (d+l)*((a-c)*(a-c)-2*(d+l)*(2*d+l)) := by
  unfold score
  grind

theorem equal_mass_trial (a c d : R) :
    score a c d 0 2 0 0 0 1 1 = 4*(a-c-2*d) ∧
    score a c d 0 2 0 0 0 2 0 = 4*(a-c-2*d) := by
  unfold score
  grind

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem sq (x : R) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact OrderedRing.mul_nonneg h h
  · exact OrderedRing.mul_nonneg_of_nonpos_of_nonpos (by grind) (by grind)

theorem share (a c d l x y z u v w : R)
    (hc : 2*d+2*l ≤ c) (hx : 0 ≤ x) (hu : 0 ≤ u)
    (h₁ : score a c d l (x+u) y z 0 v w ≤ 0)
    (h₂ : score a c d l 0 y z (x+u) v w ≤ 0) :
    score a c d l x y z u v w ≤ 0 := by
  by_cases hs : x+u = 0
  · have h : u = 0 := by grind
    subst u
    rw [show x+0 = x by grind] at h₁
    exact h₁
  have b := OrderedRing.mul_nonneg (show 0 ≤ x+u by grind)
    (OrderedRing.mul_nonneg (show 0 ≤ c-2*d-2*l by grind) (OrderedRing.mul_nonneg hx hu))
  have v₁ := OrderedRing.mul_nonpos_of_nonneg_of_nonpos hx h₁
  have v₂ := OrderedRing.mul_nonpos_of_nonneg_of_nonpos hu h₂
  have ident := chord a c d l x y z u v w
  apply Classical.byContradiction
  intro h
  have := OrderedRing.mul_pos (show 0 < x+u by grind)
    (show 0 < score a c d l x y z u v w by grind)
  grind

theorem one_two (a c d l x v w : R) (hd : 0 < d) (hl : 0 ≤ l)
    (det : (a-c)*(a-c) ≤ 2*(d+l)*(2*d+l)) :
    score a c d l x 0 0 0 v w ≤ 0 := by
  have b := OrderedRing.mul_nonneg (show 0 ≤ 2*(d+l)*(2*d+l)-(a-c)*(a-c) by grind)
    (sq (v+w))
  have k := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg
    (show 0 ≤ 2*(d+l) by grind) hl) (sq (v-w))
  have z := sq (2*(d+l)*x-(a-c)*(v+w))
  have ident := one_two_identity a c d l x v w
  apply Classical.byContradiction
  intro h
  have := OrderedRing.mul_pos (show 0 < 4*(d+l) by grind)
    (show 0 < score a c d l x 0 0 0 v w by grind)
  grind

theorem single (a c d l x y z : R) (hd : 0 < d) (hl : 0 ≤ l) :
    score a c d l x y z 0 0 0 ≤ 0 := by
  have := OrderedRing.mul_nonneg (show 0 ≤ d by grind) (sq (x+y+z))
  have hx := sq x
  have hy := sq y
  have hz := sq z
  have := OrderedRing.mul_nonneg hl (show 0 ≤ x*x+y*y+z*z by grind)
  unfold score
  grind

/-- The sharp branch while c ≥ 2d+2l. The equality case is witnessed above. -/
theorem optimal (a c d l x y z u v w : R)
    (hd : 0 < d) (hl : 0 ≤ l) (hc : 2*d+2*l ≤ c)
    (det : (a-c)*(a-c) ≤ 2*(d+l)*(2*d+l))
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    score a c d l x y z u v w ≤ 0 := by
  apply share _ _ _ _ _ _ _ _ _ _ hc hx hu
  all_goals rw [rotate]
  all_goals apply share _ _ _ _ _ _ _ _ _ _ hc hy hv
  all_goals rw [rotate]
  all_goals apply share _ _ _ _ _ _ _ _ _ _ hc hz hw
  · exact single _ _ _ _ _ _ _ hd hl
  · rw [exchange]
    exact one_two _ _ _ _ _ _ _ hd hl det
  · rw [exchange, rotate, rotate]
    exact one_two _ _ _ _ _ _ _ hd hl det
  · rw [rotate]
    exact one_two _ _ _ _ _ _ _ hd hl det
  · rw [exchange, rotate]
    exact one_two _ _ _ _ _ _ _ hd hl det
  · rw [rotate, rotate]
    exact one_two _ _ _ _ _ _ _ hd hl det
  · exact one_two _ _ _ _ _ _ _ hd hl det
  · rw [exchange]
    exact single _ _ _ _ _ _ _ hd hl

#print axioms optimal
#print axioms witness
#print axioms equal_mass_trial
end FirstContact
