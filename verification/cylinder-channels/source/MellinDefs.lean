import Mathlib

namespace CylinderBand.Mellin

noncomputable section

/-- A connected open rectangle around the real axis. -/
def strip (a : ℝ) : Set ℂ := {z | a < z.re ∧ z.re < 3 ∧ |z.im| < 1}

/-- Exponentially damped prefix. -/
def damped (F : ℝ → ℂ) (z : ℂ) (u : ℝ) : ℂ := F u * Complex.exp (-z * (u : ℂ))

/-- Vertical line with the Fourier convention of Mathlib. -/
def line (G : ℂ → ℂ) (z : ℂ) (t : ℝ) : ℂ :=
  G (z + ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)

@[simp] theorem line_zero (G : ℂ → ℂ) (z : ℂ) : line G z 0 = G z := by
  simp [line]

end

end CylinderBand.Mellin

#print axioms CylinderBand.Mellin.line_zero
