import GreenSampleDrift

/-! Keep the logarithmic factor in the integrated displacement estimate. -/
noncomputable section
namespace GreenSampleSharp
open Finset PrimeHorn PrimeHorn.AllRanks FieldTarget GreenWaveCell GreenRankCarry
open GreenMovingCylinder (edge endpoints)
open private clippedLogEndpoint from DyadicCellArea

def tail (a : ℝ) := (a+3)*Real.exp (-a/2)

theorem decay (a b : ℝ) :
    2*(Real.exp (-(1/2:ℝ)*a)-Real.exp (-(1/2:ℝ)*b)) * (2*(a+1)) ≤
      4 * (tail a - tail b) := by
  have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp ((b-a)/2))
    (Real.exp_pos (-b/2)).le
  rw [← Real.exp_add, show (b-a)/2 + -b/2 = -a/2 by ring] at he
  rw [show -(1/2:ℝ)*a = -a/2 by ring, show -(1/2:ℝ)*b = -b/2 by ring]
  unfold tail
  linarith only [he]

theorem log_le {u v : ℝ} (hu : 0 ≤ u) {k : ℕ} (hk : k ∈ s u v) :
    Real.log ((k+1:ℕ):ℝ) ≤ edge u v k + 1 := by
  have h1 : 1 ≤ ⌊Real.exp u⌋₊ := Nat.le_floor (by simpa using Real.one_le_exp hu)
  have h2 : 1 ≤ k := h1.trans (mem_Ico.mp hk).1
  have hp : (0:ℝ) < k := Nat.cast_pos.mpr h2
  have he : Real.log (k:ℝ) ≤ v := (Real.log_le_iff_le_exp hp).mpr
    (Nat.lt_ceil.mp (mem_Ico.mp hk).2).le
  have ha : Real.log (k:ℝ) ≤ edge u v k :=
    le_max_of_le_right (le_min he le_rfl)
  have ht : ((k+1:ℕ):ℝ) ≤ 2 * k := by
    push_cast
    linarith [show (1:ℝ) ≤ k by exact_mod_cast h2]
  refine (Real.log_le_log (by positivity) ht).trans ?_
  rw [Real.log_mul (by norm_num) hp.ne']
  linarith only [ha,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem cell {u v : ℝ} (hu : 0 ≤ u) {k : ℕ} (hk : k ∈ s u v) :
    h u v k * (2 * Real.log ((k+1:ℕ):ℝ)) ≤
      4 * (tail (edge u v k) - tail (edge u v (k+1))) :=
  (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (log_le hu hk) (by norm_num : (0:ℝ) ≤ 2))
    (h_nonneg u v k)).trans (decay (edge u v k) (edge u v (k+1)))

theorem l1 (P : PlaceChoices) (g : ℕ → ℕ) (hg : ∀ k, g k ≤ k)
    {u v : ℝ} (hu : 0 ≤ u) (hv : u ≤ v) {C : ℝ}
    (hc : ∀ k ∈ s u v, ((k+1-g k : ℕ):ℝ) ≤ C) :
    (∑ k ∈ s u v, h u v k * |X k - Y (g k)|) ≤
      C * 4 * ((u+3)*Real.exp (-u/2) - (v+3)*Real.exp (-v/2)) := by
  have hle : ⌊Real.exp u⌋₊ ≤ ⌈Real.exp v⌉₊ := by
    exact_mod_cast (Nat.floor_le (Real.exp_nonneg u)).trans
      ((Real.exp_le_exp.mpr hv).trans (Nat.le_ceil (Real.exp v)))
  let f := fun k => tail (edge u v k)
  have ht : ∑ k ∈ s u v, (f (k+1) - f k) = tail v - tail u := by
    rw [s,sum_Ico_eq_sub _ hle,sum_range_sub,sum_range_sub]
    dsimp only [f]
    rw [(endpoints hu hv).1,(endpoints hu hv).2]
    ring
  have hs : (∑ k ∈ s u v, (f k - f (k+1))) = tail u - tail v := by
    rw [sum_sub_distrib] at ht ⊢
    linarith only [ht]
  change _ ≤ C * 4 * (tail u - tail v)
  rw [← hs, mul_assoc, mul_sum, mul_sum]
  apply sum_le_sum
  intro k hk
  have h1 := mul_le_mul_of_nonneg_left (GreenSampleDrift.displacement P (hg k)) (h_nonneg u v k)
  rw [mul_left_comm (h u v k)] at h1
  exact h1.trans (mul_le_mul (hc k hk) (cell hu hk)
    (mul_nonneg (h_nonneg _ _ _) (mul_nonneg (by norm_num) (Real.log_natCast_nonneg _)))
    ((Nat.cast_nonneg _).trans (hc k hk)))

#print axioms decay
#print axioms log_le
#print axioms cell
#print axioms l1
end GreenSampleSharp
