import GreenCarryCost

/-! Causal sampling at variable delays. Latency includes the next cell. -/
noncomputable section
namespace GreenSampleDrift
open Finset PrimeHorn PrimeHorn.AllRanks FieldTarget GreenWaveCell
open SuperZetaResearch.LiuComparison DyadicPrimeWindow
open GreenRankCarry GreenPreviousSigns GreenPrimeTest
open GreenMovingCylinder (edge endpoints)

variable (P : PlaceChoices)

theorem initial (k : ℕ) (hk : k ≤ 1) : Y k = 0 := by
  rw [Y, window_eq_sum _ (Nat.cast_nonneg k)]
  apply sum_eq_zero
  intro i hi
  have h : i < k := by exact_mod_cast (mem_filter.mp hi).2.2
  have h0 : i = 0 := by omega
  have h1 : k = 1 := by omega
  have he := (mem_filter.mp hi).2.1
  norm_num [h0,h1] at he

include P in theorem displacement {j k : ℕ} (hj : j ≤ k) :
    |X k - Y j| ≤ ((k+1-j : ℕ):ℝ) * (2 * Real.log ((k+1:ℕ):ℝ)) := by
  have hs (i : ℕ) (hi : i ∈ Ico j (k+1)) :
      |Y (i+1) - Y i| ≤ 2 * Real.log ((k+1:ℕ):ℝ) := by
    rcases (Nat.zero_le i).eq_or_lt with hz | hp
    · subst i
      rw [initial 1 le_rfl, initial 0 (by decide), sub_self, abs_zero]
      exact mul_nonneg (by norm_num) (Real.log_natCast_nonneg _)
    rw [next_score]
    exact (GreenCarryCost.one_step P hp).trans (mul_le_mul_of_nonneg_left
      (Real.log_le_log (by positivity) (Nat.cast_le.mpr (mem_Ico.mp hi).2)) (by norm_num))
  have ht : (∑ i ∈ Ico j (k+1), (Y (i+1) - Y i)) = X k - Y j := by
    rw [sum_Ico_eq_sub _ (hj.trans (Nat.le_succ k)), sum_range_sub, sum_range_sub, next_score]
    ring
  rw [← ht]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa only [sum_const, Nat.card_Ico, nsmul_eq_mul] using sum_le_sum hs

variable (g : ℕ → ℕ)
def sample : History := fun k => paint P (g k)

variable (hg : ∀ k, g k ≤ k) {u v : ℝ}

private theorem mono_edge (hu : 0 ≤ u) {k : ℕ} (hk : k ∈ s u v) :
    edge u v k ≤ edge u v (k+1) := by
  have hp : 0 < k :=
    (show 1 ≤ ⌊Real.exp u⌋₊ from Nat.le_floor (by simpa using Real.one_le_exp hu)).trans
      (mem_Ico.mp hk).1
  exact max_le_max le_rfl
    (min_le_min le_rfl (Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ k)))

include hg

theorem weighted (hu : 0 ≤ u) :
    wrong u v (sample P g) ≤ ∑ k ∈ s u v, ((k+1-g k : ℕ):ℝ) *
      (32 * (Real.exp (-edge u v k/4) - Real.exp (-edge u v (k+1)/4))) := by
  unfold wrong
  apply sum_le_sum
  intro k hk
  have he := (GreenSignPrice.mismatch (X k) (Y (g k))).trans (displacement P (hg k))
  have lab : label (sample P g) k = label (paint P) (g k) := rfl
  rw [lab, live_label, orient, m]
  have h1 := mul_le_mul_of_nonneg_left he (h_nonneg u v k)
  rw [mul_ite,mul_zero,mul_left_comm (h u v k)] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (GreenCarryCost.log_le hu hk) (by norm_num : (0:ℝ) ≤ 2))
    (h_nonneg u v k)).trans (GreenCarryCost.decay (mono_edge hu hk))

theorem full (hu : 0 ≤ u) (hv : u ≤ v) {C : ℝ}
    (hc : ∀ k ∈ s u v, ((k+1-g k : ℕ):ℝ) ≤ C) :
    wrong u v (sample P g) ≤ C * 32 * (Real.exp (-u/4) - Real.exp (-v/4)) := by
  have hle : ⌊Real.exp u⌋₊ ≤ ⌈Real.exp v⌉₊ := by
    exact_mod_cast (Nat.floor_le (Real.exp_nonneg u)).trans
      ((Real.exp_le_exp.mpr hv).trans (Nat.le_ceil (Real.exp v)))
  let f := fun k => Real.exp (-edge u v k/4)
  have ht : ∑ k ∈ s u v, (f (k+1) - f k) = Real.exp (-v/4) - Real.exp (-u/4) := by
    rw [s,sum_Ico_eq_sub _ hle,sum_range_sub,sum_range_sub]
    dsimp only [f]
    rw [(endpoints hu hv).1,(endpoints hu hv).2]
    ring
  have hs : (∑ k ∈ s u v, (f k - f (k+1))) = Real.exp (-u/4) - Real.exp (-v/4) := by
    rw [sum_sub_distrib] at ht ⊢
    linarith only [ht]
  rw [← hs, mul_assoc, mul_sum, mul_sum]
  refine (weighted P g hg hu).trans (sum_le_sum fun k hk => ?_)
  exact mul_le_mul_of_nonneg_right (hc k hk) (mul_nonneg (by norm_num)
    (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith only [mono_edge hu hk]))))

include P in theorem weighted_l1 (hu : 0 ≤ u) :
    (∑ k ∈ s u v, h u v k * |X k - Y (g k)|) ≤ ∑ k ∈ s u v, ((k+1-g k : ℕ):ℝ) *
      (32 * (Real.exp (-edge u v k/4) - Real.exp (-edge u v (k+1)/4))) := by

  apply sum_le_sum
  intro k hk
  have h1 := mul_le_mul_of_nonneg_left (displacement P (hg k)) (h_nonneg u v k)
  rw [mul_left_comm (h u v k)] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (GreenCarryCost.log_le hu hk) (by norm_num : (0:ℝ) ≤ 2))
    (h_nonneg u v k)).trans (GreenCarryCost.decay (mono_edge hu hk))

include P in theorem l1 (hu : 0 ≤ u) (hv : u ≤ v) {C : ℝ}
    (hc : ∀ k ∈ s u v, ((k+1-g k : ℕ):ℝ) ≤ C) :
    (∑ k ∈ s u v, h u v k * |X k - Y (g k)|) ≤ C * 32 * (Real.exp (-u/4) - Real.exp (-v/4)) := by
  have hle : ⌊Real.exp u⌋₊ ≤ ⌈Real.exp v⌉₊ := by
    exact_mod_cast (Nat.floor_le (Real.exp_nonneg u)).trans
      ((Real.exp_le_exp.mpr hv).trans (Nat.le_ceil (Real.exp v)))
  let f := fun k => Real.exp (-edge u v k/4)
  have ht : ∑ k ∈ s u v, (f (k+1) - f k) = Real.exp (-v/4) - Real.exp (-u/4) := by
    rw [s,sum_Ico_eq_sub _ hle,sum_range_sub,sum_range_sub]
    dsimp only [f]
    rw [(endpoints hu hv).1,(endpoints hu hv).2]
    ring
  have hs : (∑ k ∈ s u v, (f k - f (k+1))) = Real.exp (-u/4) - Real.exp (-v/4) := by
    rw [sum_sub_distrib] at ht ⊢
    linarith only [ht]
  rw [← hs, mul_assoc, mul_sum, mul_sum]
  refine (weighted_l1 P g hg hu).trans (sum_le_sum fun k hk => ?_)
  exact mul_le_mul_of_nonneg_right (hc k hk) (mul_nonneg (by norm_num)
    (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith only [mono_edge hu hk]))))

theorem uniform (hu : 0 ≤ u) (hv : u ≤ v) {C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ k ∈ s u v, ((k+1-g k : ℕ):ℝ) ≤ C) :
    wrong u v (sample P g) ≤ C * 32 * Real.exp (-u/4) :=
  (full P g hg hu hv hc).trans (mul_le_mul_of_nonneg_left
    (sub_le_self _ (Real.exp_pos _).le) (by positivity))

#print axioms initial
#print axioms displacement
#print axioms weighted
#print axioms full
#print axioms weighted_l1
#print axioms l1
#print axioms uniform
end GreenSampleDrift
