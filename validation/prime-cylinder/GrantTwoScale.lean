import Mathlib

/-! Declarations from the two-scale project of Alex Grant, revision b2ede9d2215c9b9a5b9c5228b0cc47e759e193d7.
The two proof bodies are reproduced under the accompanying MIT license. -/

namespace GrantTwoScale

theorem collective_scalar_comparison
    (d n H M L δ : ℝ) (hn : 0 < n) (hnd : n ≤ d) (hH : 0 ≤ H)
    (h : d * (H - 3 * L) ≤ n * (H - M + L) + 2 * δ) :
    M ≤ L + (3 * d * L + 2 * δ) / n := by
  have hp : 0 ≤ (d - n) * H := mul_nonneg (sub_nonneg.mpr hnd) hH
  have hs : n * M ≤ n * L + 3 * d * L + 2 * δ := by nlinarith
  have hd : M - L ≤ (3 * d * L + 2 * δ) / n := by
    apply (le_div_iff₀ hn).2
    nlinarith
  linarith

theorem fixed_zero_exponents (β : ℝ) (hβ : 1 / 2 < β) (hβ1 : β < 1) :
    ∃ α ε θ : ℝ, 1 / 4 < α ∧ 1 - β < α ∧ α < 1 / 2 ∧
      0 < ε ∧ ε < 2 * α / 100 ∧ 6 * ε < α + β - 1 ∧
      1 / 2 < θ ∧ 1 + 6 * ε - α < θ ∧ θ < β := by
  let α : ℝ := (max (1 / 4) (1 - β) + 1 / 2) / 2
  have hmax : max (1 / 4 : ℝ) (1 - β) < 1 / 2 := max_lt (by norm_num) (by linarith)
  have ha1 : 1 / 4 < α := by dsimp [α]; have := le_max_left (1 / 4 : ℝ) (1 - β); linarith
  have ha2 : 1 - β < α := by dsimp [α]; have := le_max_right (1 / 4 : ℝ) (1 - β); linarith
  have ha3 : α < 1 / 2 := by dsimp [α]; linarith
  let ε : ℝ := min (2 * α / 100) ((α + β - 1) / 6) / 2
  have he0 : 0 < ε := by
    have ha : 0 < α := by linarith
    have hs : 0 < α + β - 1 := by linarith
    dsimp [ε]
    positivity
  have he1 : ε < 2 * α / 100 := by
    dsimp [ε]; have := min_le_left (2 * α / 100) ((α + β - 1) / 6); nlinarith
  have he2 : 6 * ε < α + β - 1 := by
    dsimp [ε]; have := min_le_right (2 * α / 100) ((α + β - 1) / 6); nlinarith
  let θ : ℝ := (max (1 / 2) (1 + 6 * ε - α) + β) / 2
  have ht : max (1 / 2 : ℝ) (1 + 6 * ε - α) < β := max_lt hβ (by linarith)
  refine ⟨α, ε, θ, ha1, ha2, ha3, he0, he1, he2, ?_, ?_, ?_⟩
  · dsimp [θ]; have := le_max_left (1 / 2 : ℝ) (1 + 6 * ε - α); linarith
  · dsimp [θ]; have := le_max_right (1 / 2 : ℝ) (1 + 6 * ε - α); linarith
  · dsimp [θ]; linarith

#print axioms collective_scalar_comparison
#print axioms fixed_zero_exponents
end GrantTwoScale
