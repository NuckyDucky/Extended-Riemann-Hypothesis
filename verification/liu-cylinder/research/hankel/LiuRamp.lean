import CylinderPair
import LiuEndpoint

/-!
A dilation of a ramp gives the compact two-interval tent, with no
boundary terms at a prime. Positive recursion then reconstructs
increments from successive tent readings. The analytic integral against
the explicit density is a separate written argument.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.TurnPulse.Smooth
open Finset Real

def ramp (y : ℝ) := max 0 (y-1)/y

theorem ramp_tent {r y : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hy : 0 < y) :
    ramp (y/r) - (1+r)*ramp y + r*ramp (r*y) = tent r y / y := by
  have h : r * max 0 (y/r-1) = max 0 (y-r) := by
    rw [mul_max_of_nonneg _ _ hr.le,mul_zero,mul_sub,mul_div_cancel₀ _ hr.ne',mul_one]
  rw [Pair.tent_of_depth hr hr1,← h,ramp,ramp,ramp]
  field_simp
  ring

def density (u : ℝ) := if u ≤ 1 then 6-8*u+3*u^2 else 1/u^2

theorem positive {u : ℝ} (hu : 0 < u) : 0 < density u := by
  unfold density
  split
  · nlinarith [sq_nonneg (3*u-4)]
  · positivity

/-- The two primitives of the density and its first moment. -/
def mass (y : ℝ) := if y ≤ 1 then 6*y-4*y^2+y^3 else 4-1/y
def moment (y : ℝ) := if y ≤ 1 then 3*y^2-8/3*y^3+3/4*y^4 else log y+13/12

theorem liu_weight {y : ℝ} (hy : 0 < y) :
    Scott.Endpoint.F y = mass y - moment y / y := by
  unfold Scott.Endpoint.F Scott.Endpoint.low Scott.Endpoint.high mass moment
  split <;> field_simp <;> ring

/-- For positive a take a = √r. Inputs are normalized increments,
and u are normalized integrals of the tent. -/
theorem unroll (a : ℝ) (A u : ℕ → ℝ) (h : ∀ n, A n = u n + a * A (n+1)) (J : ℕ) :
    A 0 = (∑ j ∈ range J, a^j*u j) + a^J*A J := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [ih,sum_range_succ,h J,pow_succ]
    ring

theorem transfer {a C : ℝ} (ha : 0 ≤ a) (A u : ℕ → ℝ)
    (h : ∀ n, A n = u n + a * A (n+1)) (J : ℕ)
    (hb : ∀ j < J, u j ≤ C) :
    A 0 ≤ (∑ j ∈ range J, a^j)*C + a^J*A J := by
  rw [unroll a A u h J,Finset.sum_mul]
  exact add_le_add_left (sum_le_sum fun j hj =>
    mul_le_mul_of_nonneg_left (hb j (mem_range.mp hj)) (pow_nonneg ha j)) _

#print axioms ramp_tent
#print axioms positive
#print axioms liu_weight
#print axioms unroll
#print axioms transfer
end FieldTarget.CylinderThesis.TurnPulse.Smooth
