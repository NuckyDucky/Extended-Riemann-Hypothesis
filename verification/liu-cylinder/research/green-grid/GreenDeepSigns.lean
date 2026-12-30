import GreenOffsetDecision

/-! Separate large signed readings from every possible recent disagreement.
This argument is entirely on the discriminant-23 prime cylinder. -/
noncomputable section
namespace GreenDeepSigns
open Finset PrimeHorn PrimeHorn.AllRanks FieldTarget GreenWaveCell GreenRankCarry
open GreenPrimeTest GreenPreviousSigns GreenReverseBudget GreenSquareSampling
open GreenMovingCylinder (edge endpoints)
open GreenSampleSharp (tail)

def threshold (u : ℝ) (k : ℕ) := Real.exp (u/2) * (2 * Real.log ((k+1:ℕ):ℝ))
def retained (u v : ℝ) := (s u v).filter fun k => threshold u k < |X k|
def removed (u v : ℝ) := ∑ k ∈ s u v, if threshold u k < |X k| then 0 else m u v k
def above (u v : ℝ) := ∑ k ∈ retained u v, max (h u v k * X k) 0
def below (u v : ℝ) := ∑ k ∈ retained u v, max (-(h u v k * X k)) 0
def price (u v : ℝ) := min (above u v) (below u v)

variable (P : PlaceChoices) {u v : ℝ}

theorem threshold_nonneg (u : ℝ) (k : ℕ) : 0 ≤ threshold u k :=
  mul_nonneg (Real.exp_pos _).le (mul_nonneg (by norm_num) (Real.log_natCast_nonneg _))

theorem envelope (hu : 0 ≤ u) (hv : u ≤ v) :
    (∑ k ∈ s u v, h u v k * threshold u k) ≤ 4*(u+3) := by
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
  refine le_trans ?_ (GreenSquareSampling.linear (u := u) (hu.trans hv))
  rw [E, ← hs, mul_assoc, mul_sum, mul_sum]
  apply sum_le_sum
  intro k hk
  rw [threshold, mul_left_comm (h u v k)]
  exact mul_le_mul_of_nonneg_left (GreenSampleSharp.cell hu hk) (Real.exp_pos _).le

theorem discard (hu : 0 ≤ u) (hv : u ≤ v) : removed u v ≤ 4*(u+3) := by
  refine le_trans ?_ (envelope hu hv)
  unfold removed
  apply sum_le_sum
  intro k _
  split
  · exact mul_nonneg (h_nonneg _ _ _) (threshold_nonneg _ _)
  · rename_i he
    exact mul_le_mul_of_nonneg_left (not_lt.mp he) (h_nonneg _ _ _)

include P in
theorem unanimous {k j : ℕ} (hu : 0 ≤ u) (hk : k ∈ retained u v)
    (hj : j ≤ k) (hδ : k+1-j ≤ stride u) :
    (0 < X k ∧ 0 < Y j) ∨ (X k < 0 ∧ Y j < 0) := by
  have hs := (mem_filter.mp hk).2
  have hc : ((k+1-j : ℕ):ℝ) ≤ Real.exp (u/2) :=
    (Nat.cast_le.mpr hδ).trans (stride_le hu)
  have he : |X k - Y j| ≤ threshold u k := (GreenSampleDrift.displacement P hj).trans
    (mul_le_mul_of_nonneg_right hc (mul_nonneg (by norm_num) (Real.log_natCast_nonneg _)))
  obtain ⟨hl,hr⟩ := abs_lt.mp (he.trans_lt hs)
  rcases le_total 0 (X k) with h|h
  · rw [abs_of_nonneg h] at hl hr
    left
    constructor <;> linarith
  · rw [abs_of_nonpos h] at hl hr
    right
    constructor <;> linarith

theorem agree {k : ℕ} (hu : 0 ≤ u) (hk : k ∈ retained u v) (a : ℕ) :
    label (GreenOffsetMean.offset P u a) k = orient k := by
  let j := GreenSparseCylinder.grid (stride u) a k
  change label (paint P) j = orient k
  rw [live_label,orient]
  rcases unanimous P hu hk (show j ≤ k from Nat.sub_le _ _)
      (GreenSparseCylinder.grid_age a k (positive u)) with h|h
  · rw [ite_eq_left h.2.le, ite_eq_left h.1.le]
  · rw [ite_eq_right (not_le.mpr h.2), ite_eq_right (not_le.mpr h.1)]

include P in
theorem separation {k l : ℕ} (hu : 0 ≤ u) (hl : l ∈ retained u v) (hkl : k < l)
    (opp : orient k ≠ orient l) : stride u < l-k := by
  by_contra! hn
  have h := unanimous P hu hl (show k+1 ≤ l from hkl) (by omega)
  rw [next_score] at h
  apply opp
  unfold orient
  rcases h with h|h
  · rw [ite_eq_left h.2.le, ite_eq_left h.1.le]
  · rw [ite_eq_right (not_le.mpr h.2), ite_eq_right (not_le.mpr h.1)]

theorem band (hu : 0 ≤ u) (hv : u ≤ v) :
    price u v ≤ area P u v ∧ area P u v ≤ price u v + 4*(u+3) := by
  have hp : above u v ≤ ∑ k ∈ s u v, max (h u v k * X k) 0 :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => le_max_right _ _)
  have hn : below u v ≤ ∑ k ∈ s u v, max (-(h u v k * X k)) 0 :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => le_max_right _ _)
  rw [area_eq_full_window P hu hv,pos_cells hu hv,neg_cells hu hv,price]
  refine ⟨min_le_min hp hn,?_⟩
  suffices H : min (∑ k ∈ s u v, max (h u v k * X k) 0)
      (∑ k ∈ s u v, max (-(h u v k * X k)) 0) ≤
      min (above u v) (below u v) + removed u v from
    H.trans (add_le_add_right (discard hu hv) _)
  rw [← min_add_add_right]
  apply min_le_min
  · rw [above,retained,sum_filter,removed,← sum_add_distrib]
    apply sum_le_sum
    intro k _
    split
    · simp
    · rw [zero_add,m]
      have he : |h u v k * X k| = h u v k * |X k| := by rw [abs_mul,abs_of_nonneg (h_nonneg _ _ _)]
      exact max_le ((le_abs_self _).trans_eq he) ((abs_nonneg _).trans_eq he)
  · rw [below,retained,sum_filter,removed,← sum_add_distrib]
    apply sum_le_sum
    intro k _
    split
    · simp
    · rw [zero_add,m]
      have he : |h u v k * X k| = h u v k * |X k| := by rw [abs_mul,abs_of_nonneg (h_nonneg _ _ _)]
      exact max_le ((neg_le_abs _).trans_eq he) ((abs_nonneg _).trans_eq he)

theorem criterion : CofinalGreenRankArea P ↔ small price := by
  constructor
  · exact transfer (g := area P) (by norm_num : (0:ℝ)<1)
      (fun hu hv => by rw [one_mul]; exact (band P hu hv).1)
  · exact GreenSparseRead.linear_error (f := area P) (fun hu hv => (band P hu hv).2)

theorem forced (bad : ¬ CofinalGreenRankArea P) :
    ∃ κ : ℝ, 0 < κ ∧ κ < 1/2 ∧ ∀ δ : ℝ, 0 < δ → ∃ t : ℝ, ∀ a ≥ t,
      Real.exp (κ*a) < above a ((1+δ)*a) ∧ Real.exp (κ*a) < below a ((1+δ)*a) := by
  rw [criterion P] at bad
  unfold small at bad
  push Not at bad
  simpa only [price,lt_min_iff] using bad

/-- This part of the signed response is identical for every phase.
The centering uses the original window throughout. -/
def common (a b : ℝ) := ∑ k ∈ retained a b, m a b k * |witness a b k|

theorem same_response (hu : 0 ≤ u) (a : ℕ) :
    (∑ k ∈ retained u v, m u v k * witness u v k *
      label (GreenOffsetMean.offset P u a) k) = common u v := by
  refine sum_congr rfl fun k hk => ?_
  rw [agree P hu hk a, GreenSignEnvelope.signed, mul_assoc]

theorem response_bound (hu : 0 ≤ u) (hv : u ≤ v) (a : ℕ) :
    |R u v (GreenOffsetMean.offset P u a) - common u v| ≤ 8*(u+3) := by
  have hf := discard hu hv
  refine le_trans (b := 2 * removed u v) ?_ (by linarith only [hf])
  rw [GreenSignEnvelope.expand, ← same_response P hu a, retained, sum_filter,
    ← sum_sub_distrib, removed, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
  split
  · simp
  · rw [sub_zero, abs_mul, abs_mul]
    have hw : |witness u v k| ≤ 2 := by
      refine (abs_sub _ _).trans ?_
      have hs : |orient k| = 1 := by unfold orient; split <;> simp
      linarith only [hs,GreenSignEnvelope.slope_unit u v]
    have hn : 0 ≤ m u v k := mul_nonneg (h_nonneg _ _ _) (abs_nonneg _)
    have hl : |label (GreenOffsetMean.offset P u a) k| = 1 := by
      unfold label
      split <;> simp
    rw [hl, mul_one, abs_of_nonneg hn, mul_comm 2]
    exact mul_le_mul_of_nonneg_left hw hn

#print axioms same_response
#print axioms response_bound
#print axioms threshold_nonneg
#print axioms envelope
#print axioms discard
#print axioms unanimous
#print axioms agree
#print axioms separation
#print axioms band
#print axioms criterion
#print axioms forced
end GreenDeepSigns
