import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

noncomputable section
namespace PrimeOrb.Fejer31
open Real Finset

def D (L : ℕ) (t : ℝ) : ℝ :=
  ∑ p ∈ range L, ∑ q ∈ range L, Real.cos (((p:ℝ)-(q:ℝ))*t)

def S (N : ℕ) (c θ : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ i ∈ range N, c i * sin (t * θ i)

private theorem expand_pair (N : ℕ) (c θ : ℕ → ℝ) (t : ℝ) :
    2 * S N c θ t ^ 2 = ∑ i ∈ range N, ∑ j ∈ range N,
      c i*c j*(cos (t*(θ i-θ j))-cos (t*(θ i+θ j))) := by
  rw [S,sq,sum_mul,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_sum,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [mul_sub t,mul_add t,cos_sub,cos_add]
  ring

private theorem exchange (N L : ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℝ) :
    (∑ p ∈ range L, ∑ q ∈ range L, ∑ i ∈ range N, ∑ j ∈ range N, f p q i j) =
    ∑ i ∈ range N, ∑ j ∈ range N, ∑ p ∈ range L, ∑ q ∈ range L, f p q i j := by
  have h (p : ℕ) : (∑ q ∈ range L, ∑ i ∈ range N, ∑ j ∈ range N, f p q i j) =
      ∑ i ∈ range N, ∑ j ∈ range N, ∑ q ∈ range L, f p q i j := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  simp_rw [h]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem gram (N L : ℕ) (c θ : ℕ → ℝ) :
    2*(∑ p ∈ range L, ∑ q ∈ range L, S N c θ ((p:ℝ)-q)^2) =
    ∑ i ∈ range N, ∑ j ∈ range N, c i*c j*(D L (θ i-θ j)-D L (θ i+θ j)) := by
  simp_rw [mul_sum,expand_pair]
  rw [exchange]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  simp_rw [D,← sum_sub_distrib,mul_sum]

#print axioms gram
end PrimeOrb.Fejer31
end

