import CylinderPairPaint

/-!
In normalized coordinates (a,b) the pair energy is a²+b².
The centered pair is maximal in positive part on the diagonal. After one
full turn, a difference of just two ordinates erases any linear mean.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.TurnPulse.Pair
open Real

/-- P is the raw cross term with equal normalized heights.
The diagonal coefficient is c = β (1-exp(-β))/6. -/
def excess (P c u a b : ℝ) :=
  a*b*P - c*(a^2+b^2+a*b*u)

theorem pair_loss (P c u a b : ℝ) :
    excess P c u a b = a*b*excess P c u 1 1 - c*(a-b)^2 := by
  unfold excess
  ring

theorem optimal_pair {c a b : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (P u : ℝ) :
    2 * max 0 (excess P c u a b) ≤ (a^2+b^2)*max 0 (excess P c u 1 1) := by
  have hm := le_max_right (0:ℝ) (excess P c u 1 1)
  have hz := le_max_left (0:ℝ) (excess P c u 1 1)
  rw [pair_loss P c u a b, mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2), mul_zero]
  refine max_le (mul_nonneg (add_nonneg (sq_nonneg a) (sq_nonneg b)) hz) ?_
  linarith only [mul_le_mul_of_nonneg_left hm (mul_nonneg ha hb),
    mul_nonneg hc (sq_nonneg (a-b)),mul_nonneg (sq_nonneg (a-b)) hz]

/-- U(Y) denotes the actual raw ordinate. -/
def atRadius (U : ℝ → ℝ) (c X : ℝ) := (U X - c*X) / √X

def turn (U : ℝ → ℝ) (X : ℝ) := (8*U X - U (8*X)) / √X

theorem cancel_mean (U : ℝ → ℝ) (c X : ℝ) :
    turn U X = 8 * atRadius U c X - √8 * atRadius U c (8*X) := by
  unfold turn atRadius
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 8),← div_div]
  rw [← mul_div_assoc (√8), mul_div_cancel₀ _ (by positivity : (√(8:ℝ)) ≠ 0)]
  ring

theorem cube (U : ℝ → ℝ) (m : ℝ) :
    turn U (m^3) = (8*U (m^3) - U ((2*m)^3)) / √(m^3) := by
  rw [turn,show (2*m)^3 = 8*m^3 by ring]

theorem helix_turn {K : ℕ} (hK : 23 ≤ K) (β m : ℝ) (c : ℝ) :
    let U := ordinate (fromColor K) β
    (8*ordinate (fromPaint K) β (m^3) - ordinate (fromPaint K) β ((2*m)^3)) / √(m^3) =
      8 * atRadius U c (m^3) - √8 * atRadius U c ((2*m)^3) := by
  rw [← same_first_reading hK]
  dsimp only
  rw [← cube, cancel_mean _ c, show (2*m)^3 = 8*m^3 by ring]

#print axioms pair_loss
#print axioms optimal_pair
#print axioms cancel_mean
#print axioms cube
#print axioms helix_turn
end FieldTarget.CylinderThesis.TurnPulse.Pair
