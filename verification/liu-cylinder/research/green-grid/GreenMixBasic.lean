import GreenTower

/-! The analytic interface for positive delays of the common signal. -/
noncomputable section
namespace GreenMix
open Complex MeasureTheory Set Filter

structure Signal (g : ℝ → ℝ) (Φ : ℂ → ℂ) : Prop where
  meas : Measurable g
  growth : ∃ C : ℝ, ∀ u : ℝ, 0 ≤ u → |g u| ≤ C * Real.exp (2 * u)
  laplace : ∀ s : ℂ, 2 < s.re → Φ s = ∫ u in Ioi (0 : ℝ), (g u : ℂ) * cexp (-s * u)

inductive Delay : (ℂ → ℂ) → Prop
  | one : Delay (fun _ => 1)
  | step {A : ℂ → ℂ} (prev : Delay A) {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t) :
    Delay (fun s => (1 + (c : ℂ) * cexp (-(t : ℂ) * s)) * A s)

def area (g : ℝ → ℝ) (u v : ℝ) : ℝ := ∫ x in Icc u v, max (g x) 0

def cf (Φ : ℂ → ℂ) (z : ℂ) (k : ℕ) : ℂ :=
  (-1) ^ k * iteratedDeriv k Φ z / (k.factorial : ℂ)

def read (Φ : ℂ → ℂ) (σ γ : ℝ) (η : ℂ) (k : ℕ) : ℝ :=
  (cf Φ (σ : ℂ) k).re + (η * cf Φ ((σ : ℂ) + γ * I) k).re

end GreenMix
