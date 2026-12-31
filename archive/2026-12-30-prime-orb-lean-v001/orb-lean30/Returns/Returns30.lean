import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace OrbReturns30
open Real Filter Topology

/-- Taylor data for the two partials at the moving critical point.
Here E = t² + t⁴ e, E^(3/2) = t³ + t⁵ w and x is the phase displacement. -/
theorem moving (x t H A B e w R S b₁ b₃ T : ℝ) (hH : 0 < H)
    (stationary : H*x + A*(t^2+t^4*e) + t^4*R +
      (t^3+t^5*w)/π * (B+t^2*S) = 0) :
    x + (b₁*t+b₃*t^3+t^4*T) =
      b₁*t + (-A/H)*t^2 + (b₃-B/(π*H))*t^3 +
      t^4*(T-(A*e+R+t*(S+w*B+t^2*w*S)/π)/H) := by
  have hp := Real.pi_pos
  field_simp at stationary ⊢
  linear_combination stationary

theorem frozen (x E H A R : ℝ) (hH : 0 < H)
    (stationary : H*x + A*E + E^2*R = 0) :
    x = -A/H*E + E^2*(-R/H) := by
  field_simp
  linear_combination stationary

/-- Odd periods p=2k+1. The left endpoint is excluded. -/
theorem branch (k : ℤ) (u θ : ℝ) (phase : θ = 2*(k:ℝ)+1-2*u) :
    (-1 < θ ∧ θ ≤ 1) ↔ (⌊u⌋ = k ∧ 1-2*Int.fract u = θ) := by
  rw [Int.floor_eq_iff]
  constructor
  · intro h
    have hu : (k:ℝ) ≤ u ∧ u < (k:ℝ)+1 := by constructor <;> linarith
    refine ⟨hu, ?_⟩
    rw [Int.fract, Int.floor_eq_iff.mpr hu]
    linarith
  · rintro ⟨⟨h₁,h₂⟩,_⟩
    constructor <;> linarith

theorem lattice (k m n : ℤ) (u θ d : ℝ) (phase : θ = 2*(k:ℝ)+1-2*u)
    (lo : 0 < θ) (hi : θ < 1) (half : d = 1/2 + (n:ℝ)) :
    Int.fract u = 1/2-θ/2 ∧ Int.fract (d+u-(m:ℝ)) = 1-θ/2 := by
  have hf : ⌊d+u-(m:ℝ)⌋ = k+n-m := by
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  constructor
  · linarith [((branch k u θ phase).mp ⟨by linarith, hi.le⟩).2]
  · rw [Int.fract, hf]
    push_cast
    linarith

/-- Leading displacement along a sequence, with clock normalized by t²=κΔ.
A bounded shift implies the hypothesis shift/p → 0 as p tends to infinity. -/
theorem displacement (p t Δ shift : ℕ → ℝ) (κ : ℝ) (hk : 0 < κ)
    (clock : ∀ n, t n ^ 2 = κ * Δ n)
    (phase : ∀ n, (1-shift n/p n)*(p n*t n) = 2*π)
    (small : Tendsto (fun n => shift n/p n) atTop (𝓝 0)) :
    Tendsto (fun n => p n ^ 2 * Δ n) atTop (𝓝 (4*π^2/κ)) := by
  have ht : Tendsto (fun n => p n*t n) atTop (𝓝 (2*π)) := by
    have g := (tendsto_const_nhds (x := (2*π))).div
      ((tendsto_const_nhds (x := (1:ℝ))).sub small) (by norm_num)
    rw [sub_zero, div_one] at g
    exact g.congr ( fun n => by
      have hn : 1-shift n/p n ≠ 0 := fun h => by
        have := phase n
        rw [h, zero_mul] at this
        linarith [Real.pi_pos]
      exact (div_eq_iff hn).mpr (by exact (phase n).symm.trans (mul_comm _ _)))
  have g := (ht.pow 2).div_const κ
  rw [show (2*π)^2/κ = 4*π^2/κ by ring] at g
  exact g.congr ( fun n => by
    change (p n * t n)^2 / κ = _
    rw [mul_pow, clock]
    field_simp)
#print axioms moving
#print axioms frozen
#print axioms branch
#print axioms lattice
#print axioms displacement
end OrbReturns30

