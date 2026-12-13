import OddIntegerBand

/-!
# A convergent integer-level formula with an explicit tail

I pay the constant 4 log(2)/π once when I change the reference grid.
-/
namespace SuperZeta.RelativeSeries
open UnitSpectrum RootBounds Real Finset Filter Topology
noncomputable section

def integerApprox (N : ℕ) : ℝ :=
  rawPrefix N - 2/π * (harmonic N : ℝ) - 4*log 2/π

def integerTail (N : ℕ) : ℝ :=
  (logHeight N^2 + logHeight N + 4) / (π^3*(N:ℝ)^2)

private theorem step {n y z : ℝ} (hn : 1 ≤ n) (hz : 0 ≤ z) (hl : z-y ≤ 1/n) :
    2*z^2*n ≤ (y^2+y+4)*(n+1)^2 - (z^2+z+4)*n^2 := by
  have hp : 0 < n := by linarith
  have h₁ : (z^2+z+4)-(y^2+y+4) ≤ (2*z+1)/n := by
    have h := mul_le_mul_of_nonneg_right hl (show 0 ≤ 2*z+1 by positivity)
    rw [one_div,inv_mul_eq_div] at h
    nlinarith [sq_nonneg (z-y)]
  have h₂ : (n+1)^2 / n ≤ n+3 := by
    rw [div_le_iff₀ hp]
    nlinarith
  have h₃ : ((z^2+z+4)-(y^2+y+4))*(n+1)^2 ≤ (2*z+1)*(n+3) := by
    apply (mul_le_mul_of_nonneg_right h₁ (sq_nonneg (n+1))).trans
    rw [div_mul_eq_mul_div,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left h₂ (by positivity)
  nlinarith only [h₃,hn,sq_nonneg (2*z-5)]

private theorem log_step {n : ℕ} (hn : 0 < n) :
    logHeight (n+1) - logHeight n ≤ 1/(n:ℝ) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  unfold logHeight
  push_cast
  rw [← log_div (by positivity) (by positivity)]
  apply (log_le_sub_one_of_pos (by positivity)).trans
  exact le_of_eq (by field_simp; ring)

theorem integer_tail_step {n : ℕ} (hn : 0 < n) :
    integerDeficit n ≤ integerTail n - integerTail (n+1) := by
  apply (integer_bound hn).trans
  have hp : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have h := step hp ((levelHeight_spec n).1.le.trans (height_log n)) (log_step hn)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  unfold integerTail
  rw [Nat.cast_succ]
  field_simp
  linarith only [h]

theorem integer_limit :
    Tendsto integerApprox atTop (𝓝 (Reference.entireCorrection 1 (1/2)).re) := by
  have ht := (log_prefix.sub (Real.tendsto_harmonic_sub_log.const_mul (2/π))).sub_const (4*log 2/π)
  rw [rootConstant,show (Reference.entireCorrection 1 (1/2)).re +
      2/π * (eulerMascheroniConstant + 2*log 2) -
      2/π*eulerMascheroniConstant - 4*log 2/π =
        (Reference.entireCorrection 1 (1/2)).re by ring] at ht
  exact ht.congr (fun n => by dsimp [integerApprox]; ring)

theorem integer_decrease (n : ℕ) :
    integerApprox n - integerApprox (n+1) = integerDeficit n := by
  unfold integerApprox rawPrefix integerDeficit endpoint
  rw [sum_range_succ,harmonic_succ]
  push_cast
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem integer_bracket {N : ℕ} (hN : 0 < N) :
    0 < integerApprox N - (Reference.entireCorrection 1 (1/2)).re ∧
    integerApprox N - (Reference.entireCorrection 1 (1/2)).re ≤ integerTail N := by
  have hm : StrictAnti integerApprox :=
    strictAnti_nat_of_succ_lt (fun n => sub_pos.mp (by rw [integer_decrease]; exact integer_positive n))
  constructor
  · exact sub_pos.mpr (lt_of_le_of_lt (le_of_tendsto integer_limit
      ((eventually_ge_atTop (N+1)).mono (fun _ h => hm.antitone h))) (hm (Nat.lt_succ_self N)))
  · apply le_of_tendsto (integer_limit.const_sub (integerApprox N))
    filter_upwards [eventually_ge_atTop N] with M hM
    have hs : (∑ n ∈ Ico N M, (integerApprox n - integerApprox (n+1))) ≤
        ∑ n ∈ Ico N M, (integerTail n - integerTail (n+1)) := by
      apply sum_le_sum
      intro n hn
      rw [integer_decrease]
      exact integer_tail_step (hN.trans_le (mem_Ico.mp hn).1)
    rw [sum_Ico_eq_sub _ hM,sum_Ico_eq_sub _ hM,
      sum_range_sub' integerApprox,sum_range_sub' integerApprox,
      sum_range_sub' integerTail,sum_range_sub' integerTail] at hs
    have ht : 0 ≤ integerTail M := by
      unfold integerTail
      apply div_nonneg _ (by positivity)
      nlinarith [sq_nonneg (logHeight M + 1/2)]
    linarith

end
end SuperZeta.RelativeSeries
#print axioms SuperZeta.RelativeSeries.integer_tail_step
#print axioms SuperZeta.RelativeSeries.integer_limit
#print axioms SuperZeta.RelativeSeries.integer_decrease
#print axioms SuperZeta.RelativeSeries.integer_bracket
