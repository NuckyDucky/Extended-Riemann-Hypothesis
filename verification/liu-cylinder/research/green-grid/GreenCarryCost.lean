import GreenRankCarry
import GreenMovingCylinder

/-! Uniform loss of the recursive one-cell prediction, valid for every
right endpoint. The estimate uses only the verified raw displacement. -/
noncomputable section
namespace GreenCarryCost
open Finset PrimeHorn PrimeHorn.AllRanks FieldTarget GreenWaveCell
open SuperZetaResearch.LiuComparison DyadicPrimeWindow
open GreenRankCarry GreenPreviousSigns GreenPrimeTest
open GreenMovingCylinder (edge endpoints)
open private clippedLogEndpoint from DyadicCellArea

theorem raw_at (P : PlaceChoices) {N k : ℕ} (hk : 0 < k) (hn : (k:ℝ) < N) :
    shellSum true P N (Real.log k) = Y k := by
  have he := Real.exp_log (Nat.cast_pos.mpr hk : 0 < (k:ℝ))
  have h := shellSum_reading true P (N := N) (u := Real.log k) (by rwa [he])
  change exactTraceReading _ = _ at h
  rw [exactTraceReading_eq,logWindow,he] at h
  exact mul_right_cancel₀ (Real.exp_pos _).ne' h.symm

theorem one_step (P : PlaceChoices) {k : ℕ} (hk : 0 < k) :
    |X k - Y k| ≤ 2 * Real.log ((k+1:ℕ) : ℝ) := by
  have hl := Real.log_le_log (Nat.cast_pos.mpr hk : 0 < (k:ℝ))
    (Nat.cast_le.mpr (Nat.le_succ k) : (k:ℝ) ≤ ((k+1:ℕ):ℝ))
  have he := raw_displacement_abs_le P (k+2) hl (Real.log_natCast_nonneg _)
  rw [raw_at P (Nat.succ_pos _) (by exact_mod_cast Nat.lt_succ_self (k+1)),
    raw_at P hk (by exact_mod_cast (show k < k+2 by omega)), next_score,
    Real.exp_log (by positivity),Real.exp_log (by positivity),
    Nat.ceil_natCast,Nat.ceil_natCast,Nat.add_sub_cancel_left,Nat.cast_one,one_mul] at he
  exact he

theorem cell (P : PlaceChoices) {u v : ℝ} (hu : 0 ≤ u) {k : ℕ} (hk : k ∈ s u v) :
    (if orient k = label (paint P) k then 0 else m u v k) ≤
      h u v k * (2 * Real.log ((k+1:ℕ):ℝ)) := by
  have h1 : 1 ≤ ⌊Real.exp u⌋₊ := Nat.le_floor (by simpa using Real.one_le_exp hu)
  have h2 : 0 < k := h1.trans (mem_Ico.mp hk).1
  have he := (GreenSignPrice.mismatch (X k) (Y k)).trans (one_step P h2)
  rw [live_label,orient,m]
  simpa only [mul_ite,mul_zero] using mul_le_mul_of_nonneg_left he (h_nonneg u v k)

theorem log_le {u v : ℝ} (hu : 0 ≤ u) {k : ℕ} (hk : k ∈ s u v) :
    Real.log ((k+1:ℕ):ℝ) ≤ 4 * Real.exp (edge u v k/4) := by
  have h1 : 1 ≤ ⌊Real.exp u⌋₊ := Nat.le_floor (by simpa using Real.one_le_exp hu)
  have h2 : 1 ≤ k := h1.trans (mem_Ico.mp hk).1
  have hp : (0:ℝ) < k := Nat.cast_pos.mpr h2
  have he : Real.log (k:ℝ) ≤ v := (Real.log_le_iff_le_exp hp).mpr
    (Nat.lt_ceil.mp (mem_Ico.mp hk).2).le
  have ha : Real.log (k:ℝ) ≤ edge u v k := by
    unfold edge clippedLogEndpoint
    exact le_max_of_le_right (le_min he le_rfl)
  have ht : ((k+1:ℕ):ℝ) ≤ 2 * k := by
    push_cast
    linarith [show (1:ℝ) ≤ k by exact_mod_cast h2]
  calc
    _ ≤ Real.log (2*(k:ℝ)) := Real.log_le_log (by positivity) ht
    _ ≤ _ := by
      rw [Real.log_mul (by norm_num) hp.ne']
      linarith only [ha,Real.log_le_self (by norm_num : (0:ℝ) ≤ 2),
        Real.add_one_le_exp (edge u v k/4)]

theorem decay {a b : ℝ} (_hab : a ≤ b) :
    2*(Real.exp (-(1/2:ℝ)*a)-Real.exp (-(1/2:ℝ)*b)) * (2*(4*Real.exp (a/4))) ≤
      32 * (Real.exp (-a/4) - Real.exp (-b/4)) := by
  have square (x : ℝ) : Real.exp (-(1/2:ℝ)*x) = (Real.exp (-x/4))^2 := by
    rw [sq,← Real.exp_add]
    congr 1
    ring
  have he : Real.exp (a/4) = (Real.exp (-a/4))⁻¹ := by
    rw [show -a/4 = -(a/4) by ring,Real.exp_neg,inv_inv]
  rw [square,square,he]
  have hp := Real.exp_pos (-a/4)
  field_simp
  nlinarith only [sq_nonneg (Real.exp (-(a/4)) - Real.exp (-(b/4)))]

theorem per_cell (P : PlaceChoices) {u v : ℝ} (hu : 0 ≤ u) {k : ℕ} (hk : k ∈ s u v) :
    (if orient k = label (paint P) k then 0 else m u v k) ≤
      32 * (Real.exp (-edge u v k/4) - Real.exp (-edge u v (k+1)/4)) := by
  have hp : 0 < k :=
    (show 1 ≤ ⌊Real.exp u⌋₊ from Nat.le_floor (by simpa using Real.one_le_exp hu)).trans
      (mem_Ico.mp hk).1
  have hm : edge u v k ≤ edge u v (k+1) := max_le_max le_rfl
    (min_le_min le_rfl (Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ k)))
  exact (cell P hu hk).trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (log_le hu hk) (by norm_num : (0:ℝ) ≤ 2))
    (h_nonneg u v k)).trans (decay hm))

theorem full (P : PlaceChoices) {u v : ℝ} (hu : 0 ≤ u) (hv : u ≤ v) :
    wrong u v (paint P) ≤ 32 * (Real.exp (-u/4) - Real.exp (-v/4)) := by
  have hle : ⌊Real.exp u⌋₊ ≤ ⌈Real.exp v⌉₊ := by
    exact_mod_cast (Nat.floor_le (Real.exp_nonneg u)).trans
      ((Real.exp_le_exp.mpr hv).trans (Nat.le_ceil (Real.exp v)))
  refine (sum_le_sum (s := s u v) (fun k hk => per_cell P hu hk)).trans_eq ?_
  let g := fun k => Real.exp (-edge u v k/4)
  have ht : ∑ k ∈ s u v, (g (k+1) - g k) = Real.exp (-v/4) - Real.exp (-u/4) := by
    rw [s,sum_Ico_eq_sub _ hle,sum_range_sub,sum_range_sub]
    dsimp only [g]
    rw [(endpoints hu hv).1,(endpoints hu hv).2]
    ring
  rw [← mul_sum]
  change 32 * (∑ k ∈ s u v, (g k - g (k+1))) = _
  simp only [sum_sub_distrib] at *
  linarith only [ht]

theorem uniform (P : PlaceChoices) {u v : ℝ} (hu : 0 ≤ u) (hv : u ≤ v) :
    wrong u v (paint P) ≤ 32 * Real.exp (-u/4) := by
  linarith only [full P hu hv,Real.exp_pos (-v/4)]

theorem same_mark (P : PlaceChoices) {u v : ℝ} (hu : 0 ≤ u) (hv : u ≤ v) :
    wrong u v (paint P) ≤ 32 * Real.exp (-u/4) ∧
    |GreenWindowTensor.fit u v - R u v (paint P)| ≤ 128 * Real.exp (-u/4) := by
  have e := uniform P hu hv
  exact ⟨e,by linarith only [e,GreenSignEnvelope.error_bound u v (paint P)]⟩

#print axioms raw_at
#print axioms one_step
#print axioms cell
#print axioms log_le
#print axioms decay
#print axioms per_cell
#print axioms full
#print axioms uniform
#print axioms same_mark
end GreenCarryCost
