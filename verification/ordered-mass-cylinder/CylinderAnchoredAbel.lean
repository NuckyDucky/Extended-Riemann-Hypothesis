import CylinderEndpointMedian
import SexticCountExcursions

namespace PrimeHorn.PrimePair
open FieldTarget OrderedMass Finset SuperZetaResearch.LiuComparison
open scoped Classical
noncomputable section

/-- The historical private monotonicity lemma, kept local because the
replayed provider does not export its original private name. -/
private theorem anchored_nat_log_step_nonneg (n : ℕ) :
    0 ≤ Real.log ((n+1 : ℕ) : ℝ) - Real.log (n : ℝ) := by
  by_cases h : n = 0
  · simp [h]
  · apply sub_nonneg.mpr
    apply Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero h)
    exact_mod_cast Nat.le_succ n

/-- Actual signed count in a block starting at the integer anchor. -/
def anchoredCount (P : PlaceChoices) (m r : ℕ) : ℝ :=
  Triples.prefixCount (fun j => signedPrimeCoefficient P (m+j)) r

theorem discrepancy_step (P : PlaceChoices) (n : ℕ) :
    unshiftedDiscrepancy (n+1) - unshiftedDiscrepancy n =
      signedPrimeCoefficient P n * Real.log n := by
  rw [unshifted_discrepancy_eq_signed_prefix P (n+1),
    unshifted_discrepancy_eq_signed_prefix P n, Finset.sum_range_succ]
  ring

theorem anchored_log_sum (P : PlaceChoices) (m d : ℕ) :
    (∑ j ∈ range d, signedPrimeCoefficient P (m+j) * Real.log (m+j:ℕ)) =
      unshiftedDiscrepancy (m+d) - unshiftedDiscrepancy m := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, ih]
    change unshiftedDiscrepancy (m+d) - unshiftedDiscrepancy m +
      signedPrimeCoefficient P (m+d) * Real.log (m+d:ℕ) =
        unshiftedDiscrepancy (m+d+1) - unshiftedDiscrepancy m
    linarith only [discrepancy_step P (m+d)]

/-- Restore logarithmic weights using the historical ordered gap
identity, without replacing local counts by a uniform maximum. -/
theorem anchored_abel_identity (P : PlaceChoices) (m n : ℕ) :
    unshiftedDiscrepancy (m+(n+1)) - unshiftedDiscrepancy m =
      anchoredCount P m (n+1) * Real.log (m+n:ℕ) -
        ∑ j ∈ range n, anchoredCount P m (j+1) *
          (Real.log (m+(j+1):ℕ)-Real.log (m+j:ℕ)) := by
  rw [← anchored_log_sum P m (n+1)]
  exact Triples.ordered_gap_identity
    (fun j => signedPrimeCoefficient P (m+j))
    (fun j => Real.log (m+j:ℕ)) n

/-- Reuse the chronological window count itself. The anchor and the
terminal index must lie in the integer band of the window. -/
theorem anchored_count_eq_window_difference (P : PlaceChoices) (a b : ℝ)
    (m d : ℕ) (hm : Real.exp a/2 ≤ (m:ℝ))
    (hd : m+d ≤ ⌈Real.exp b⌉₊) :
    anchoredCount P m d =
      Triples.windowCount P a b (m+d) - Triples.windowCount P a b m := by
  induction d with
  | zero => simp [anchoredCount, Triples.prefixCount]
  | succ d ih =>
    have hd' : m+d ≤ ⌈Real.exp b⌉₊ := by omega
    have hmem : m+d ∈ Triples.windowIndices a b := by
      unfold Triples.windowIndices
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),
        hm.trans (Nat.cast_le.mpr (by omega : m ≤ m+d))⟩
    have hstep : Triples.windowCount P a b (m+d+1) -
        Triples.windowCount P a b (m+d) = signedPrimeCoefficient P (m+d) := by
      unfold Triples.windowCount
      rw [Triples.groupPrefix_step, ite_eq_left hmem]
    have hcount : anchoredCount P m (d+1) =
        anchoredCount P m d + signedPrimeCoefficient P (m+d) := by
      exact Finset.sum_range_succ (f := fun j => signedPrimeCoefficient P (m+j)) d
    rw [hcount, ih hd']
    change Triples.windowCount P a b (m+d) - Triples.windowCount P a b m +
      signedPrimeCoefficient P (m+d) =
        Triples.windowCount P a b (m+d+1) - Triples.windowCount P a b m
    linarith only [hstep]

theorem anchored_count_excursion_bounds (P : PlaceChoices) (a b : ℝ)
    (m d : ℕ) (hm : Real.exp a/2 ≤ (m:ℝ))
    (hd : m+d ≤ ⌈Real.exp b⌉₊) :
    -Triples.maxExcursion (Triples.windowCount P a b) 1 ⌈Real.exp b⌉₊ ≤
        anchoredCount P m d ∧
      anchoredCount P m d ≤
        Triples.maxExcursion (Triples.windowCount P a b) (-1) ⌈Real.exp b⌉₊ := by
  rw [anchored_count_eq_window_difference P a b m d hm hd]
  have hlo := Triples.maxExcursion_bounds (Triples.windowCount P a b) 1
    (show m ≤ m+d by omega) hd
  have hhi := Triples.maxExcursion_bounds (Triples.windowCount P a b) (-1)
    (show m ≤ m+d by omega) hd
  constructor <;> linarith only [hlo,hhi]

/-- This envelope retains every actual count excursion and logarithmic
gap. Log differences, rather than quotients, also cover anchor zero. -/
def anchoredAbelEnvelope (P : PlaceChoices) (m : ℕ) : ℕ → ℝ
  | 0 => 0
  | n+1 => |anchoredCount P m (n+1)| * Real.log (m+n:ℕ) +
      ∑ j ∈ range n, |anchoredCount P m (j+1)| *
        (Real.log (m+(j+1):ℕ)-Real.log (m+j:ℕ))

theorem anchored_abel_abs_bound (P : PlaceChoices) (m d : ℕ) :
    |unshiftedDiscrepancy (m+d) - unshiftedDiscrepancy m| ≤
      anchoredAbelEnvelope P m d := by
  cases d with
  | zero => simp [anchoredAbelEnvelope]
  | succ n =>
    rw [anchored_abel_identity]
    unfold anchoredAbelEnvelope
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (Real.log_natCast_nonneg (m+n))]
    have hs : |∑ j ∈ range n, anchoredCount P m (j+1) *
          (Real.log (m+(j+1):ℕ)-Real.log (m+j:ℕ))| ≤
        ∑ j ∈ range n, |anchoredCount P m (j+1)| *
          (Real.log (m+(j+1):ℕ)-Real.log (m+j:ℕ)) := by
      apply (abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro j _
      have hj : 0 ≤ Real.log (m+(j+1):ℕ)-Real.log (m+j:ℕ) :=
        by simpa only [Nat.add_assoc] using anchored_nat_log_step_nonneg (m+j)
      rw [abs_mul, abs_of_nonneg hj]
    linarith only [hs]

def prefixGapEnvelope (P : PlaceChoices) (m n : ℕ) : ℝ :=
  anchoredAbelEnvelope P (min m n) (max m n-min m n)

theorem prefix_gap_envelope_bound (P : PlaceChoices) (m n : ℕ) :
    |unshiftedDiscrepancy m - unshiftedDiscrepancy n| ≤
      prefixGapEnvelope P m n := by
  unfold prefixGapEnvelope
  rcases le_total m n with h|h
  · rw [min_eq_left h, max_eq_right h, abs_sub_comm]
    have hh := anchored_abel_abs_bound P m (n-m)
    rw [show m+(n-m)=n by omega] at hh
    exact hh
  · rw [min_eq_right h, max_eq_left h]
    have hh := anchored_abel_abs_bound P n (m-n)
    rw [show n+(m-n)=m by omega] at hh
    exact hh

/-- Distance to a crossing interval costs at most the smaller endpoint
deviation. Crossing itself costs exactly zero. -/
theorem distance_le_endpoint_deviations (l h s : ℝ) (hlh : l ≤ h) :
    translationDistance l h s ≤ min |s-l| |s-h| := by
  unfold translationDistance
  by_cases hsl : s ≤ l
  · rw [max_eq_right (sub_nonneg.mpr hsl),
      max_eq_left (sub_nonpos.mpr (hsl.trans hlh)),add_zero,
      abs_of_nonpos (sub_nonpos.mpr hsl),
      abs_of_nonpos (sub_nonpos.mpr (hsl.trans hlh))]
    exact le_min (by linarith) (by linarith)
  · have hls : l ≤ s := le_of_not_ge hsl
    by_cases hsh : s ≤ h
    · rw [max_eq_left (sub_nonpos.mpr hls),
        max_eq_left (sub_nonpos.mpr hsh),zero_add]
      exact le_min (abs_nonneg _) (abs_nonneg _)
    · have hhs : h ≤ s := le_of_not_ge hsh
      rw [max_eq_left (sub_nonpos.mpr hls),
        max_eq_right (sub_nonneg.mpr hhs),zero_add,
        abs_of_nonneg (sub_nonneg.mpr hls),
        abs_of_nonneg (sub_nonneg.mpr hhs)]
      exact le_min (by linarith) (by linarith)

/-- Charge neither crossing cells nor mass beyond the smaller capacity.
In the remaining cells charge the smaller of the two Abel envelopes. -/
def anchoredCellEnvelope (P : PlaceChoices) (m k : ℕ) : ℝ :=
  if (cellInterval k).1 ≤ unshiftedDiscrepancy m ∧
      unshiftedDiscrepancy m ≤ (cellInterval k).2 then 0
  else min (cellCapacity k)
    (min (prefixGapEnvelope P m (k/2+1)) (prefixGapEnvelope P m (k+1)))

theorem cell_penalty_le_anchored_envelope (P : PlaceChoices) (m k : ℕ) :
    cellPenalty (unshiftedDiscrepancy m) k ≤ anchoredCellEnvelope P m k := by
  unfold anchoredCellEnvelope
  split_ifs with hc
  · unfold cellPenalty translationDistance
    rw [max_eq_left (sub_nonpos.mpr hc.1),
      max_eq_left (sub_nonpos.mpr hc.2),zero_add]
    exact min_le_right _ _
  · unfold cellPenalty
    apply min_le_min le_rfl
    refine (distance_le_endpoint_deviations _ _ _ (cell_interval_order k)).trans ?_
    unfold cellInterval crossingInterval
    dsimp only
    rcases le_total (unshiftedDiscrepancy (k/2+1))
        (unshiftedDiscrepancy (k+1)) with h|h
    · rw [min_eq_left h,max_eq_right h]
      exact min_le_min (prefix_gap_envelope_bound P m (k/2+1))
        (prefix_gap_envelope_bound P m (k+1))
    · rw [min_eq_right h,max_eq_left h]
      rw [min_comm |unshiftedDiscrepancy m-unshiftedDiscrepancy (k+1)|
        |unshiftedDiscrepancy m-unshiftedDiscrepancy (k/2+1)|]
      exact min_le_min (prefix_gap_envelope_bound P m (k/2+1))
        (prefix_gap_envelope_bound P m (k+1))

def anchoredCellMoment (P : PlaceChoices) (N : ℕ) (a b : ℝ) (m : ℕ) : ℝ :=
  ∑ k ∈ range N, cellWeight a b k * anchoredCellEnvelope P m k

theorem residual_le_anchored_cell_moment (P : PlaceChoices) {N : ℕ} (m : ℕ)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hN : Real.exp b < N) :
    min (gross N positiveWeight a b) (gross N negativeWeight a b) -
        overlap (shiftedAllocation N (unshiftedDiscrepancy m)) a b ≤
      AllRanks.area P a b + anchoredCellMoment P N a b m := by
  rw [residual_eq_finite_cell_loss P (unshiftedDiscrepancy m) ha hab hN]
  have hs : (∑ k ∈ range N, cellWeight a b k *
      cellPenalty (unshiftedDiscrepancy m) k) ≤ anchoredCellMoment P N a b m := by
    unfold anchoredCellMoment
    exact Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left
      (cell_penalty_le_anchored_envelope P m k) (cell_weight_nonneg a b k))
  linarith only [hs]

/-- One actual fixed allocation inherits the estimates from every
integer anchor; reuse the existing integrated optimum. -/
theorem optimal_residual_le_anchored_moments (P : PlaceChoices) {N : ℕ}
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hN : Real.exp b < N) :
    ∃ z ∈ cellCandidates N, ∀ m : ℕ,
      min (gross N positiveWeight a b) (gross N negativeWeight a b) -
          overlap (shiftedAllocation N z) a b ≤
        AllRanks.area P a b + anchoredCellMoment P N a b m := by
  obtain ⟨z,hz,hmin⟩ := optimal_shift_residual P ha hab hN
  exact ⟨z,hz,fun m => (hmin (unshiftedDiscrepancy m)).trans
    (residual_le_anchored_cell_moment P m ha hab hN)⟩

end
end PrimeHorn.PrimePair

#print axioms PrimeHorn.PrimePair.discrepancy_step
#print axioms PrimeHorn.PrimePair.anchored_log_sum
#print axioms PrimeHorn.PrimePair.anchored_abel_identity
#print axioms PrimeHorn.PrimePair.anchored_count_eq_window_difference
#print axioms PrimeHorn.PrimePair.anchored_count_excursion_bounds
#print axioms PrimeHorn.PrimePair.anchored_abel_abs_bound
#print axioms PrimeHorn.PrimePair.prefix_gap_envelope_bound
#print axioms PrimeHorn.PrimePair.distance_le_endpoint_deviations
#print axioms PrimeHorn.PrimePair.cell_penalty_le_anchored_envelope
#print axioms PrimeHorn.PrimePair.residual_le_anchored_cell_moment
#print axioms PrimeHorn.PrimePair.optimal_residual_le_anchored_moments
