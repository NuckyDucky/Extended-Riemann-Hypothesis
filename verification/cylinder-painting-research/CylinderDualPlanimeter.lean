import Mathlib.Algebra.DualNumber
import Mathlib.Analysis.Quaternion
import Mathlib.Tactic

namespace CylinderDualPlanimeter
open scoped Quaternion DualNumber
noncomputable section

theorem square_zero_tag : (ε : DualNumber ℝ)^2 = 0 :=
  DualNumber.eps_pow_two

theorem quaternion_square_zero (q : ℍ[ℝ]) (h : q^2 = 0) : q = 0 := by
  simpa using h

/-- The central tag commutes with all Hamilton paint inside the extension. -/
theorem central_paint_tag (q : DualNumber ℍ[ℝ]) : Commute ε q :=
  DualNumber.commute_eps_left q

/-- Twice the signed Green edge. Each coordinate pair is its ordinary and
first-order part. The transverse direction has a constant raw tag. -/
theorem tagged_jump (s d m n t : ℝ) :
    let X : DualNumber ℝ := ⟨t*s,0⟩
    let Y : DualNumber ℝ := ⟨t*d,t⟩
    let X' : DualNumber ℝ := ⟨t*(s+m),0⟩
    let Y' : DualNumber ℝ := ⟨t*(d+n),t⟩
    (X*Y'-Y*X').snd = -t^2*m := by
  change t*s*t + 0*(t*(d+n)) - (t*d*0+t*(t*(s+m))) = _
  ring

/-- Each entry is (prime position, signed tag weight). The tail is constant
from the preceding position up to this jump. Order by position for integration. -/
def tailIntegral (a : ℝ) : List (ℝ × ℝ) → ℝ
  | [] => 0
  | (p,c)::rest => (p-a)*(c+(rest.map Prod.snd).sum)+tailIntegral p rest

theorem recover_endpoint (a : ℝ) (events : List (ℝ × ℝ)) :
    (events.map (fun e => e.1*e.2)).sum =
      a*(events.map Prod.snd).sum+tailIntegral a events := by
  induction events generalizing a with
  | nil => simp [tailIntegral]
  | cons e rest ih =>
    rcases e with ⟨p,c⟩
    simp only [List.map_cons,List.sum_cons,tailIntegral]
    rw [ih p]
    ring

end
end CylinderDualPlanimeter

#print axioms CylinderDualPlanimeter.square_zero_tag
#print axioms CylinderDualPlanimeter.quaternion_square_zero
#print axioms CylinderDualPlanimeter.central_paint_tag
#print axioms CylinderDualPlanimeter.tagged_jump
#print axioms CylinderDualPlanimeter.recover_endpoint
