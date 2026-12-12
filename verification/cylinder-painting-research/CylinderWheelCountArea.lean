import CylinderPlanimeter

namespace CylinderWheelCountArea
open PrimeHorn.Planimeter

/-- Apply a rotation represented by its cosine and sine to a transverse vector. -/
def rotatePlane (r a : ℝ × ℝ) : ℝ × ℝ :=
  (r.1*a.1-r.2*a.2, r.2*a.1+r.1*a.2)

/-- The equilateral dot product -1/2 forces the mixed edge to oppose one
unit corner's edge, on every piece of the common rotation and its return chord. -/
theorem mixed_turn (r s a b : ℝ × ℝ) (hab : a.1*b.1+a.2*b.2 = -(1/2:ℝ)) :
    mixedEdge (rotatePlane r a) (rotatePlane r b) (rotatePlane s a) (rotatePlane s b)
      = -edge r s := by
  unfold mixedEdge rotatePlane edge
  dsimp
  linear_combination (r.1*s.2-r.2*s.1)*hab

/-- Positions are logarithms of prime locations. Marks are signed counts. -/
abbrev Events := List (ℝ × ℝ)

def shadow (left level right : ℝ) : Events → ℝ
  | [] => level*(right-left)
  | (p,c)::rest => level*(p-left) + shadow p (level+c) right rest

def aboveFloor (floor left level right : ℝ) : Events → Prop
  | [] => floor ≤ level ∧ left ≤ right
  | (p,c)::rest => floor ≤ level ∧ left ≤ p ∧ aboveFloor floor p (level+c) right rest

theorem weighted_sum_eq_rectangle_sub_shadow (events : Events) (left level right : ℝ) :
    (events.map (fun e => e.1*e.2)).sum =
      (level+(events.map Prod.snd).sum)*right - level*left - shadow left level right events := by
  induction events generalizing left level with
  | nil => simp [shadow]; ring
  | cons head tail ih =>
    rcases head with ⟨p,c⟩
    simp only [List.map_cons, List.sum_cons, shadow]
    rw [ih p (level+c)]
    ring

theorem shadow_lower (events : Events) (floor left level right : ℝ)
    (h : aboveFloor floor left level right events) :
    floor*(right-left) ≤ shadow left level right events := by
  induction events generalizing left level with
  | nil => exact mul_le_mul_of_nonneg_right h.1 (sub_nonneg.mpr h.2)
  | cons head tail ih =>
    rcases head with ⟨p,c⟩
    obtain ⟨hlevel,hp,htail⟩ := h
    have hnext := ih p (level+c) htail
    have hprev := mul_le_mul_of_nonneg_right hlevel (sub_nonneg.mpr hp)
    simp only [shadow]
    linarith

/-- The restricted score has factor eight. Multiply each shell's positive
reading by its nonnegative rail width before adding to the Step 5 area. -/
theorem positive_rail_cell_bound (events : Events) (floor left right width : ℝ)
    (hw : 0 ≤ width) (h : aboveFloor floor left 0 right events) :
    width * max (8 * (events.map (fun e => e.1*e.2)).sum) 0 ≤
    width * max (8*((events.map Prod.snd).sum*right - floor*(right-left))) 0 := by
  apply mul_le_mul_of_nonneg_left _ hw
  apply max_le_max_right
  rw [weighted_sum_eq_rectangle_sub_shadow events left 0 right]
  linarith [shadow_lower events floor left 0 right h]

end CylinderWheelCountArea

#print axioms CylinderWheelCountArea.mixed_turn
#print axioms CylinderWheelCountArea.weighted_sum_eq_rectangle_sub_shadow
#print axioms CylinderWheelCountArea.shadow_lower
#print axioms CylinderWheelCountArea.positive_rail_cell_bound
