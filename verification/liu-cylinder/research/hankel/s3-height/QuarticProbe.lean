import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The two real offsets 1 and 2 give a positive quartic probe.
All variables are real. The analytic expression for the completed
logarithmic derivative and its prime enclosures are external inputs.
-/

noncomputable section
namespace FieldTarget.CylinderThesis.Quartic

/-- Average of the two normalized rational readings at horizontal
offsets ±√b from the symmetry line. The squared vertical gap is y. -/
def reading (u y b : ℝ) : ℝ :=
  (y+u-b) / ((y+u-b)^2+4*y*b)

def probe (y b : ℝ) : ℝ := reading 1 y b - reading 4 y b

theorem conjugate_pair {a v y : ℝ} (ha : 1 ≤ a) (hy : 0 ≤ y)
    (hv : v^2 ≤ 1/4) :
    (a-v) / ((a-v)^2+y) + (a+v) / ((a+v)^2+y) =
      2*a*reading (a^2) y (v^2) := by
  have h₁ : 0 < (a-v)^2+y := by
    have hv' : 0 < a-v := by nlinarith
    positivity
  have h₂ : 0 < (a+v)^2+y := by
    have hv' : 0 < a+v := by nlinarith
    positivity
  have h₃ : 0 < (y+a^2-v^2)^2 + 4*y*v^2 := by
    have ht : 0 < y+a^2-v^2 := by nlinarith
    positivity
  unfold reading
  rw [← mul_div_assoc, div_add_div _ _ h₁.ne' h₂.ne',
    div_eq_div_iff (mul_ne_zero h₁.ne' h₂.ne') h₃.ne']
  ring

theorem probe_pos {y b : ℝ} (hy : 0 ≤ y) (hb : 0 ≤ b)
    (h : b ≤ 1/4) : 0 < probe y b := by
  have h₁ : 0 < y+1-b := by linarith
  have h₂ : 0 < y+4-b := by linarith
  unfold probe reading
  apply sub_pos.mpr
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have e : 0 < (y+1-b)*(y+4-b)-4*y*b := by
    nlinarith [mul_nonneg hy (sub_nonneg.mpr h), sq_nonneg (y-b)]
  linarith

theorem pair_floor {y b : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 1/4)
    (hb : 0 ≤ b) (h : b ≤ 1/4) : 16/15 ≤ 2 * probe y b := by
  have h₁ : 0 < y+1-b := by linarith
  have h₂ : 0 < y+4-b := by linarith
  have low : 1/(1+y) ≤ reading 1 y b := by
    unfold reading
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg hb (show 0 ≤ 1-3*y-b by linarith)]
  have a : (4:ℝ)/5 ≤ 1/(1+y) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have high : reading 4 y b ≤ 4/15 := by
    unfold reading
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg hy hb,
      mul_nonneg (show 0 ≤ y+4-b-15/4 by linarith) h₂.le]
  unfold probe
  linarith

theorem single_floor {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 1/4) :
    48/85 ≤ probe y 0 := by
  have hid : probe y 0 = 3/((1+y)*(4+y)) := by
    simp only [probe, reading, sub_zero, mul_zero, add_zero]
    field_simp
    ring
  rw [hid, le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg hy (sub_nonneg.mpr hy')]

/-- A positive remainder below the single-root threshold has no room
for an extra root. The inequality also excludes a reflected pair. -/
theorem no_missing {D known extra : ℝ} (h : known + extra ≤ D)
    (hD : D-known < 48/85)
    (hcost : 48/85 ≤ extra ∨ 16/15 ≤ extra) : False := by
  rcases hcost with a|a <;> linarith

end FieldTarget.CylinderThesis.Quartic
