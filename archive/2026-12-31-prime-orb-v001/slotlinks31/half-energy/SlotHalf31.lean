import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

noncomputable section
namespace PrimeOrb.SlotHalf31

/-- The two channels in the half-sum, half-difference convention. -/
def G (u v : ℝ) := (u + v) / 2
def H (u v : ℝ) := (u - v) / 2
def read (u v x y : ℝ) := (u + v) * x + (u - v) * y

theorem energy (u v : ℝ) (h : u^2 + v^2 = 1) (c : ℝ) :
    (c * G u v)^2 + (c * H u v)^2 = c^2 / 2 := by
  unfold G H
  calc
    _ = (u^2 + v^2) * (c^2 / 2) := by ring
    _ = _ := by rw [h, one_mul]

theorem recover (u v : ℝ) (h : u^2 + v^2 = 1) (c : ℝ) :
    read u v (c * G u v) (c * H u v) = c := by
  unfold read G H
  calc
    _ = (u^2 + v^2) * c := by ring
    _ = _ := by rw [h, one_mul]

/-- Squared Euclidean error with exact orthogonal remainder. -/
theorem residual (u v : ℝ) (h : u^2 + v^2 = 1) (x y : ℝ) :
    (read u v x y)^2 + ((u - v)*x - (u + v)*y)^2 = 2*(x^2 + y^2) := by
  unfold read
  calc
    _ = (u^2 + v^2) * (2*(x^2 + y^2)) := by ring
    _ = _ := by rw [h, one_mul]

/-- The squared operator norm is exactly two, attained at (G,H). -/
theorem sharp (u v : ℝ) (h : u^2 + v^2 = 1) (B : ℝ) :
    (∀ x y : ℝ, (read u v x y)^2 ≤ B * (x^2 + y^2)) ↔ 2 ≤ B := by
  constructor
  · intro hb
    have hw := hb (1 * G u v) (1 * H u v)
    rw [recover u v h, energy u v h] at hw
    linarith only [hw]
  · intro hb x y
    apply le_trans _ (mul_le_mul_of_nonneg_right hb (add_nonneg (sq_nonneg x) (sq_nonneg y)))
    rw [← residual u v h x y]
    exact le_add_of_nonneg_right (sq_nonneg _)

/-- Even an arbitrary alternative linear decoder must pay the same minimum.
    The squared coefficient distance measures its excess exactly. -/
theorem excess (u v : ℝ) (h : u^2 + v^2 = 1) (a b : ℝ)
    (hi : a * G u v + b * H u v = 1) :
    a^2 + b^2 = 2 + (a - (u + v))^2 + (b - (u - v))^2 := by
  unfold G H at hi
  linarith only [hi,h]

theorem branch (c x y : ℝ) :
    c * G 1 0 = c / 2 ∧ c * H 1 0 = c / 2 ∧ read 1 0 x y = x + y := by
  unfold G H read
  exact ⟨by ring, by ring, by ring⟩

theorem half_energy (u v : ℝ) (h : u^2 + v^2 = 1) :
    (∀ c, (c * G u v)^2 + (c * H u v)^2 = c^2 / 2 ∧
      read u v (c * G u v) (c * H u v) = c) ∧
    (∀ B : ℝ, (∀ x y : ℝ, (read u v x y)^2 ≤ B * (x^2 + y^2)) ↔ 2 ≤ B) ∧
    (∀ a b : ℝ, a * G u v + b * H u v = 1 →
      a^2 + b^2 = 2 + (a - (u + v))^2 + (b - (u - v))^2) ∧
    (∀ c x y : ℝ, c * G 1 0 = c / 2 ∧ c * H 1 0 = c / 2 ∧ read 1 0 x y = x + y) :=
  ⟨fun c => ⟨energy u v h c, recover u v h c⟩, sharp u v h, excess u v h, branch⟩

#print axioms energy
#print axioms recover
#print axioms residual
#print axioms sharp
#print axioms excess
#print axioms branch
#print axioms half_energy
end PrimeOrb.SlotHalf31
