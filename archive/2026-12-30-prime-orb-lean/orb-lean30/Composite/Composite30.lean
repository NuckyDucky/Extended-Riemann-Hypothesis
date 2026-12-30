import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

namespace OrbComposite30
/-- §95. Accumulated full reading and the change caused by the squares.
The two errors have independent absolute bounds. -/
theorem drift (S S₁ τ Γ δ t E F : ℝ)
    (full : |S₁ + Γ * (1 - 2 * δ / 3) * t / 2| ≤ E)
    (sq : |S - S₁ - (1 - τ) * Γ * (1 - 2 * δ / 3) * t| ≤ F) :
    |S - (1/2 - τ) * Γ * (1 - 2 * δ / 3) * t| ≤ E + F := by
  rw [abs_le] at *
  constructor <;> linarith

theorem half (S S₁ Γ δ t E F : ℝ)
    (full : |S₁ + Γ * (1 - 2 * δ / 3) * t / 2| ≤ E)
    (sq : |S - S₁ - (1 - 1/2) * Γ * (1 - 2 * δ / 3) * t| ≤ F) :
    |S| ≤ E + F := by
  simpa using drift S S₁ (1/2) Γ δ t E F full sq

theorem unique (Γ δ τ : ℝ) (hg : 0 < Γ) (hd : δ < 1) :
    (1/2 - τ) * Γ * (1 - 2 * δ / 3) = 0 ↔ τ = 1/2 := by
  have hn : 0 < 1 - 2 * δ / 3 := by linarith
  rw [mul_eq_zero, mul_eq_zero, sub_eq_zero]; simp only [hg.ne', hn.ne', or_false]; exact eq_comm

/-- §98. Correction inside the sum at a square. The common factor Φ/p
can include the cutoff at either endpoint. -/
theorem square (p b lam χ δ w : ℝ)
    (localCoeff : b * Real.log p = lam - δ / 2 * χ * Real.log p) :
    -(1/2 : ℝ) * b * Real.log (p^2) * w =
      lam * w - b * Real.log (p^2) * w - δ / 2 * χ * Real.log p * w := by
  rw [Real.log_pow]
  push_cast
  linear_combination w * localCoeff

/-- §99. Strict support, and the exponent 2/15 in cleared powers.
H is the upper bound for (1+log p)^(4+ε). -/
theorem small (p k X R H : ℝ) (hp : 0 < p) (hx : 0 < X)
    (hk : 2 ≤ k) (hr : 0 < R) (hr' : R < 2)
    (ha : p * k < R * X) (hb : k^13 ≤ R^13 * p^2 * H) (hh : 0 < H) :
    p < R * X / 2 ∧ R * X / 2 < X ∧ k^15 < R^15 * X^2 * H := by
  have h1 : 0 < k := by linarith
  refine ⟨by nlinarith, by nlinarith, ?_⟩
  calc
    k^15 = k^13 * k^2 := by ring
    _ ≤ R^13 * p^2 * H * k^2 := mul_le_mul_of_nonneg_right hb (sq_nonneg _)
    _ = R^13 * H * (p*k)^2 := by ring
    _ < R^13 * H * (R*X)^2 := by
      apply mul_lt_mul_of_pos_left _ (by positivity)
      nlinarith [show 0 < p*k by positivity]
    _ = _ := by ring

/-- §105. Three Frobenius rows, after the multiplicativity identity. -/
theorem trace (r a b A C χ ω : ℝ)
    (hm : 3*r = 2*A*((a+2*b)/2) + 4*C*((a-b)/2))
    (ht : (A=2 ∧ C=2 ∧ χ=1 ∧ ω=1) ∨
      (A=0 ∧ C=0 ∧ χ= -1 ∧ ω=1) ∨ (A=2 ∧ C= -1 ∧ χ=1 ∧ ω= -1)) :
    r = b + a*χ + (a-b)*ω := by
  rcases ht with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ <;> linarith

/-- §§99–100. Substitution in κ from the three series at 1/2. -/
theorem sign (z L C d : ℝ) (hz : z < 0) (hl : L < 4) (hc : 0 < C)
    (hd : 0 < d) (h : d < 3/4) :
    ((z-1) - d/3 * (z*L-1) - d/3 * (C-1))/2 < -1/4 := by
  have e : 0 < 1-d*L/3 := by nlinarith
  nlinarith [mul_neg_of_neg_of_pos hz e,mul_pos hd hc]

#print axioms sign
#print axioms drift
#print axioms half
#print axioms unique
#print axioms square
#print axioms small
#print axioms trace
end OrbComposite30


