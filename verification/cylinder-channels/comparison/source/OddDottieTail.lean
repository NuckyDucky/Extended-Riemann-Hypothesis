import OddRatio

/-!
# A finite enclosure from the nonreal levels
-/
namespace SuperZeta.RelativeSeries
open UnitSpectrum Real Finset Filter Topology
noncomputable section

def dottiePrefix (N : ℕ) : ℝ := ∏ n ∈ range N, dottieFactor n

def logTail (N : ℕ) : ℝ :=
  (logHeight N ^ 2 + 2*logHeight N + 2) / (π^2 * (N:ℝ))

theorem prefix_pos (N : ℕ) : 0 < dottiePrefix N :=
  prod_pos (fun n _ => dottieFactor_pos n)

private theorem log_four {n : ℕ} (hn : 4 ≤ n) : 4 ≤ logHeight n := by
  have h : exp 4 ≤ 81 := by
    rw [show exp 4 = exp 1 ^ 4 by rw [← exp_nat_mul]; norm_num]
    exact (pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le 4).trans (by norm_num)
  have hn' : 4 ≤ (n:ℝ) := by exact_mod_cast hn
  rw [logHeight,le_log_iff_exp_le (by positivity)]
  linarith

private theorem log_increment {n : ℕ} (hn : 0 < n) :
    logHeight (n+1) - logHeight n ≤ 1/(n:ℝ) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  unfold logHeight
  push_cast
  rw [← log_div (by positivity) (by positivity)]
  apply (log_le_sub_one_of_pos (by positivity)).trans
  exact le_of_eq (by field_simp; ring)

private theorem cost_step {n y z : ℝ} (hn : 4 ≤ n) (hz : 4 ≤ z) (hl : z-y ≤ 1/n) :
    z^2*n ≤ (y^2+2*y+2)*(n+1)^2 - (z^2+2*z+2)*n*(n+1) := by
  have hp : 0 < n := by linarith
  have h₁ : (z^2+2*z+2)-(y^2+2*y+2) ≤ (2*z+2)/n := by
    have h := mul_le_mul_of_nonneg_right hl (show 0 ≤ 2*z+2 by linarith)
    rw [one_div,inv_mul_eq_div] at h
    nlinarith [sq_nonneg (z-y)]
  have h₂ : (n+1)^2/n ≤ n+2+1/4 := by
    rw [div_le_iff₀ hp]
    nlinarith
  have h₃ : ((z^2+2*z+2)-(y^2+2*y+2))*(n+1)^2 ≤ (2*z+2)*(n+2+1/4) := by
    apply (mul_le_mul_of_nonneg_right h₁ (sq_nonneg (n+1))).trans
    rw [div_mul_eq_mul_div,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left h₂ (by linarith)
  nlinarith only [h₃,hz,sq_nonneg (z-4)]

theorem dottie_step {n : ℕ} (hn : 4 ≤ n) :
    -log (dottieFactor n) ≤ logTail n - logTail (n+1) := by
  apply (ratio_log hn).2.trans
  have hn' : 4 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  have h := cost_step hn' (log_four (n:=n+1) (by omega)) (log_increment (by omega))
  unfold logTail
  rw [Nat.cast_succ]
  field_simp
  linarith only [h]

theorem prefix_log (N : ℕ) :
    log (dottiePrefix N) = ∑ n ∈ range N, log (dottieFactor n) :=
  log_prod fun n _ => (dottieFactor_pos n).ne'

theorem dottie_interval {N : ℕ} (hN : 4 ≤ N) :
    0 ≤ log (dottiePrefix N / dottie) ∧ log (dottiePrefix N / dottie) ≤ logTail N := by
  rw [log_div (prefix_pos N).ne' dottie_spec.1.1.ne',prefix_log]
  have ht := log_dottie.tendsto_sum_nat.const_sub (∑ n ∈ range N, log (dottieFactor n))
  constructor
  · apply ge_of_tendsto ht
    filter_upwards [eventually_ge_atTop N] with M hM
    have hs : 0 ≤ ∑ n ∈ Ico N M, -log (dottieFactor n) :=
      sum_nonneg fun n hn => (ratio_log (hN.trans (mem_Ico.mp hn).1)).1.le
    rw [sum_neg_distrib,sum_Ico_eq_sub _ hM,neg_sub] at hs
    exact hs
  · apply le_of_tendsto ht
    filter_upwards [eventually_ge_atTop N] with M hM
    have hs : (∑ n ∈ Ico N M, -log (dottieFactor n)) ≤
        ∑ n ∈ Ico N M, (logTail n - logTail (n+1)) :=
      sum_le_sum (fun n hn => dottie_step (hN.trans (mem_Ico.mp hn).1))
    rw [sum_neg_distrib,sum_Ico_eq_sub _ hM,neg_sub,sum_Ico_eq_sub _ hM,
      sum_range_sub' logTail,sum_range_sub' logTail] at hs
    have h : 0 ≤ logTail M := by
      have hL := log_four (hN.trans hM)
      unfold logTail
      positivity
    linarith

theorem dottie_bounds {N : ℕ} (hN : 4 ≤ N) :
    dottiePrefix N / exp (logTail N) ≤ dottie ∧ dottie ≤ dottiePrefix N := by
  have hd := dottie_spec.1.1
  have hp := div_pos (prefix_pos N) hd
  obtain ⟨hl,hu⟩ := dottie_interval hN
  rw [log_le_iff_le_exp hp] at hu
  rw [← exp_le_exp,exp_zero,exp_log hp,le_div_iff₀ hd,one_mul] at hl
  refine ⟨(div_le_iff₀ (exp_pos _)).mpr ?_,hl⟩
  rw [mul_comm]
  exact (div_le_iff₀ hd).mp hu

end
end SuperZeta.RelativeSeries
#print axioms SuperZeta.RelativeSeries.prefix_pos
#print axioms SuperZeta.RelativeSeries.dottie_step
#print axioms SuperZeta.RelativeSeries.prefix_log
#print axioms SuperZeta.RelativeSeries.dottie_interval
#print axioms SuperZeta.RelativeSeries.dottie_bounds
