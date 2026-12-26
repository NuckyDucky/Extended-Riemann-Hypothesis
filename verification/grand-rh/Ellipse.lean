import Mathlib
/- Tilt by -1/2. The strict zero-free edge gives x < 1/2.
   The sign argument is explicitly restricted to this open side. -/
noncomputable section
namespace DeltaEllipse

def poly (M x g u : ℝ) :=
  (u^2-(1/2-x)^2)*(u^2+g^2)-(M^2-1/4)*u^2

theorem branch (M x g u v : ℝ)
    (hr : u^2-v^2 = M^2-1/4 + (x-1/2)^2 - g^2) (hi : u*v=(x-1/2)*g) :
    poly M x g u = 0 := by
  unfold poly
  linear_combination u^2*hr + (u*v+(x-1/2)*g)*hi

theorem boundary (M x g : ℝ) :
    poly M x g (M*(1-2*x)) =
      (1/2-x)^2*(4*M^2-1)*(g^2-4*M^2*x*(1-x)) := by unfold poly; ring

theorem ellipse (M x g u : ℝ) (hm : 1/2 < M) (hx : x < 1/2)
    (hu : 0 < u) (he : poly M x g u = 0) :
    0 ≤ 2*M*x + u - M ↔ g^2 ≤ 4*M^2*x*(1-x) := by
  let b := M*(1-2*x)
  have hb : 0 < b := mul_pos (by linarith) (by linarith)
  have p : 0 ≤ u^2+g^2-(1/2-x)^2-(M^2-1/4) := by
    apply nonneg_of_mul_nonneg_right _ (by positivity : 0 < u^2)
    have id : (u^2+g^2-(1/2-x)^2-(M^2-1/4))*u^2 = (1/2-x)^2*g^2 := by
      unfold poly at he
      linear_combination he
    rw [mul_comm,id]; positivity
  have pp : 0 < b^2+u^2+g^2-(1/2-x)^2-(M^2-1/4) := by nlinarith [sq_pos_of_pos hb]
  have e : (b-u)*(b+u)*(b^2+u^2+g^2-(1/2-x)^2-(M^2-1/4)) =
      (1/2-x)^2*(4*M^2-1)*(g^2-4*M^2*x*(1-x)) := by
    rw [← boundary]
    change _ = poly M x g b
    unfold poly at he ⊢
    linear_combination -he
  have t : 0 < (1/2-x)^2*(4*M^2-1) := mul_pos
    (sq_pos_of_pos (by linarith)) (by nlinarith)
  have c : (b-u)*(b+u)*(b^2+u^2+g^2-(1/2-x)^2-(M^2-1/4)) ≤ 0 ↔
      (1/2-x)^2*(4*M^2-1)*(g^2-4*M^2*x*(1-x)) ≤ 0 := by rw [e]
  have mulR {a b : ℝ} (h : 0 < b) : a*b ≤ 0 ↔ a ≤ 0 := by
    constructor
    · intro u
      exact le_of_not_gt fun v => (mul_pos v h).not_ge u
    · intro u
      exact mul_nonpos_of_nonpos_of_nonneg u h.le
  have mulL {a b : ℝ} (h : 0 < a) : a*b ≤ 0 ↔ b ≤ 0 := by
    rw [mul_comm,mulR h]
  rw [mulR pp, mulR (add_pos hb hu), mulL t] at c
  unfold b at c
  constructor
  · intro h
    have := c.mp (by linarith)
    linarith
  · intro h
    have := c.mpr (by linarith)
    linarith

theorem balanced (t : ℝ) :
    ((t^3+t)+2*(2*t^3-3*t))/5 = t*(t^2-1) := by ring

theorem squareTrace (t : ℝ) :
    let v := t^2-2
    v + (v^3-2*v) = 2*((t^2-1)-1) + (t^6-5*t^4+6*t^2-1) -
      (t^4-3*t^2+1) := by dsimp; ring

#print axioms branch
#print axioms boundary
#print axioms ellipse
#print axioms balanced
#print axioms squareTrace
end DeltaEllipse
