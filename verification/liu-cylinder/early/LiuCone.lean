import LiuTriplet
/-! Two middle steps of pp. 76–86. The quadratic identity holds for
each pair of coefficients before summation. The cone is the n=5,m=3,q=2
row of p. 86. The conclusions concern integer feasibility. -/
noncomputable section
namespace PrimeHorn.InnerPaint.Triplet

theorem gram_term (K u v a b : ℝ) :
    K*((v-u)*(b-a)+(v+u)*(b+a)) = 2*K*(u*a+v*b) := by ring

def admissible (x y z : ℤ) : Prop :=
  let h := x+y+z
  0 ≤ h ∧ 0 ≤ 2*h-x ∧ 0 ≤ 2*h-y ∧ 0 ≤ 2*h-z

theorem cone (x y z : ℤ) :
    let h := x+y+z
    let p := paint x y z
    admissible x y z ↔ (p.imI-p.imJ ≤ 5*h ∧ p.imI+2*p.imJ ≤ 5*h ∧
       -2*p.imI-p.imJ ≤ 5*h) := by
  rw [coordinates]
  dsimp [admissible]
  omega

theorem cone_reversed (x y z : ℤ) :
    let h := x+y+z
    paint (2*h-x) (2*h-y) (2*h-z) = -paint x y z := by
  simp only [coordinates]
  apply Quaternion.ext <;> simp

theorem sharp (x y z : ℤ) (hx : admissible x y z) :
    let h := x+y+z
    (-x) ≤ 3*h ∧ (-x=3*h ↔ y=2*h ∧ z=2*h) := by
  dsimp [admissible] at *
  omega

theorem vertex (h : ℤ) (hh : 0 ≤ h) :
    admissible (-3*h) (2*h) (2*h) ∧
    paint (-3*h) (2*h) (2*h) = ((-5*h:ℤ):Quaternion ℤ) * marks 0 := by
  constructor
  · dsimp [admissible]
    omega
  · rw [coordinates]
    change _ = ((-5*h:ℤ):Quaternion ℤ) * ⟨0,1,-1,0⟩
    generalize he : -5*h = a
    apply Quaternion.ext <;> simp <;> omega

end PrimeHorn.InnerPaint.Triplet
end
open PrimeHorn.InnerPaint.Triplet
#print axioms gram_term
#print axioms cone
#print axioms cone_reversed
#print axioms sharp
#print axioms vertex
