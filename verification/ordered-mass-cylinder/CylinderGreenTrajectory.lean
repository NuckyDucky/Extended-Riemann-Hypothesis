import CylinderAnchoredAbel
import CylinderGreenTrajectoryRankBound
import S3PrimePowerHarvest
import SexticGreenRotations

namespace PrimeHorn.PrimePair
open FieldTarget OrderedMass Finset SuperZetaResearch.LiuComparison
open private s3_power_checks permSign from S3PrimePowerHarvest
open scoped Classical
noncomputable section

/-- The anchor is the prefix immediately after the last actual green
event, with index zero as the historical sentinel. -/
def greenAnchor (P : PlaceChoices) (p : ℕ) : ℕ :=
  SexticRotation.lastGreen P p + 1

theorem green_anchor_le (P : PlaceChoices) (p : ℕ) :
    greenAnchor P p ≤ p+1 :=
  Nat.succ_le_succ (SexticRotation.lastGreen_le P p)

theorem nongreen_after_last (P : PlaceChoices) {p q : ℕ}
    (hl : SexticRotation.lastGreen P p < q) (hr : q ≤ p) :
    ¬ AllRanks.greenStep P q := by
  intro hg
  have h : q ≤ SexticRotation.lastGreen P p := by
    unfold SexticRotation.lastGreen
    exact Finset.le_sup (f := id)
      (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hr),hg⟩)
  exact (not_le_of_gt hl) h

/-- Between green events the actual signed coefficient cannot be negative.
Use the same finite S3 trace calculation as the historical count proof. -/
theorem nongreen_signed_nonneg (P : PlaceChoices) (p : ℕ)
    (hn : ¬ AllRanks.greenStep P p) : 0 ≤ signedPrimeCoefficient P p := by
  by_cases hp : p.Prime ∧ p ≠ 23
  · have hne : decodedPrimeTrace P p ≠ 2 := fun h => hn ⟨hp,h⟩
    have hall : ∀ g : Equiv.Perm (Fin 3),
        s3StandardTrace g = -1 ∨ s3StandardTrace g = 0 ∨
          s3StandardTrace g = 2 := by
      intro g
      rw [(s3_power_checks g).2.2.2.2.2]
      by_cases h : g = 1
      · subst g
        simp [permSign]
      · simp [h]
        split_ifs <;> omega
    have htrace : decodedPrimeTrace P p = -1 ∨ decodedPrimeTrace P p = 0 ∨
        decodedPrimeTrace P p = 2 := by
      unfold decodedPrimeTrace
      exact hall _
    rcases htrace with h|h|h
    · norm_num [signedPrimeCoefficient,hp,h]
    · norm_num [signedPrimeCoefficient,hp,h]
    · exact (hne h).elim
  · simp [signedPrimeCoefficient,hp]

theorem green_discrepancy_reset (P : PlaceChoices) {p : ℕ}
    (hg : AllRanks.greenStep P p) :
    unshiftedDiscrepancy (p+1) =
      unshiftedDiscrepancy p - 2*Real.log p := by
  have h := discrepancy_step P p
  have hc : signedPrimeCoefficient P p = -2 := by
    unfold AllRanks.greenStep at hg
    norm_num [signedPrimeCoefficient,hg.1,hg.2]
  rw [hc] at h
  linarith only [h]

def greenBaseValue (P : PlaceChoices) (p : ℕ) : ℝ :=
  unshiftedDiscrepancy (greenAnchor P p)

def greenRiseUpper (P : PlaceChoices) (p : ℕ) : ℝ :=
  anchoredCount P (greenAnchor P p) (p+1-greenAnchor P p) * Real.log p

/-- Between green triangles the discrepancy is a nonnegative rise from
the last reset. Its size is bounded by the actual local count, not a
global excursion or a new equidistribution assumption. -/
theorem green_rise_bounds (P : PlaceChoices) (p : ℕ) :
    0 ≤ unshiftedDiscrepancy (p+1) - greenBaseValue P p ∧
      unshiftedDiscrepancy (p+1) - greenBaseValue P p ≤ greenRiseUpper P p := by
  let m := greenAnchor P p
  let d := p+1-m
  have hm : m ≤ p+1 := green_anchor_le P p
  have hm0 : SexticRotation.lastGreen P p < m := Nat.lt_succ_self _
  have hpos : 0 < m := Nat.zero_lt_succ _
  have hd : m+d=p+1 := by dsimp [d]; omega
  have hsum := anchored_log_sum P m d
  rw [hd] at hsum
  have hcoeff (j : ℕ) (hj : j ∈ range d) :
      0 ≤ signedPrimeCoefficient P (m+j) := by
    have hjd := mem_range.mp hj
    have hq : m+j ≤ p := by omega
    exact nongreen_signed_nonneg P _ (nongreen_after_last P
      (show SexticRotation.lastGreen P p < m+j by omega) hq)
  change 0 ≤ unshiftedDiscrepancy (p+1)-unshiftedDiscrepancy m ∧
    unshiftedDiscrepancy (p+1)-unshiftedDiscrepancy m ≤
      anchoredCount P m d * Real.log p
  rw [← hsum]
  constructor
  · exact Finset.sum_nonneg (fun j hj =>
      mul_nonneg (hcoeff j hj) (Real.log_natCast_nonneg _))
  · unfold anchoredCount Triples.prefixCount
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j hj
    have hjd := mem_range.mp hj
    have hq : m+j ≤ p := by omega
    have hpj : 0 < (m+j:ℕ) := by omega
    exact mul_le_mul_of_nonneg_left
      (Real.log_le_log (Nat.cast_pos.mpr hpj) (Nat.cast_le.mpr hq))
      (hcoeff j hj)

theorem green_endpoint_band (P : PlaceChoices) (p : ℕ) :
    greenBaseValue P p ≤ unshiftedDiscrepancy (p+1) ∧
      unshiftedDiscrepancy (p+1) ≤ greenBaseValue P p + greenRiseUpper P p := by
  obtain ⟨hl,hh⟩ := green_rise_bounds P p
  constructor <;> linarith only [hl,hh]

def greenUpperValue (P : PlaceChoices) (p : ℕ) : ℝ :=
  greenBaseValue P p + greenRiseUpper P p

/-- Both dyadic endpoints retain their own chronological green reference.
A single global shift is tested against the resulting endpoint bands. -/
def greenCellEnvelope (P : PlaceChoices) (s : ℝ) (k : ℕ) : ℝ :=
  min (cellCapacity k)
    (max 0 (min (greenUpperValue P (k/2)) (greenUpperValue P k)-s) +
      max 0 (s-max (greenBaseValue P (k/2)) (greenBaseValue P k)))

theorem green_cell_crossing_band (P : PlaceChoices) (k : ℕ) :
    (cellInterval k).1 ≤ min (greenUpperValue P (k/2)) (greenUpperValue P k) ∧
      max (greenBaseValue P (k/2)) (greenBaseValue P k) ≤ (cellInterval k).2 := by
  have hl := green_endpoint_band P (k/2)
  have hh := green_endpoint_band P k
  unfold cellInterval crossingInterval greenUpperValue
  exact ⟨min_le_min hl.2 hh.2,max_le_max hl.1 hh.1⟩

theorem cell_penalty_le_green_envelope (P : PlaceChoices) (s : ℝ) (k : ℕ) :
    cellPenalty s k ≤ greenCellEnvelope P s k := by
  obtain ⟨hl,hh⟩ := green_cell_crossing_band P k
  unfold cellPenalty greenCellEnvelope translationDistance
  apply min_le_min le_rfl
  exact add_le_add (max_le_max le_rfl (sub_le_sub_right hl s))
    (max_le_max le_rfl (sub_le_sub_left hh s))

/-- A common crossing certified from the two green bands gives exact
zero matching loss for this cell. No local allocation is constructed. -/
theorem cell_penalty_zero_of_green_band (P : PlaceChoices) (s : ℝ) (k : ℕ)
    (hl : min (greenUpperValue P (k/2)) (greenUpperValue P k) ≤ s)
    (hh : s ≤ max (greenBaseValue P (k/2)) (greenBaseValue P k)) :
    cellPenalty s k = 0 := by
  obtain ⟨hl',hh'⟩ := green_cell_crossing_band P k
  exact penalty_inside (cell_capacity_nonneg k) (hl'.trans hl) (hh.trans hh')

def greenCellMoment (P : PlaceChoices) (N : ℕ) (a b s : ℝ) : ℝ :=
  ∑ k ∈ range N, cellWeight a b k * greenCellEnvelope P s k

theorem residual_le_green_cell_moment (P : PlaceChoices) {N : ℕ} (s : ℝ)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hN : Real.exp b < N) :
    min (gross N positiveWeight a b) (gross N negativeWeight a b) -
        overlap (shiftedAllocation N s) a b ≤
      AllRanks.area P a b + greenCellMoment P N a b s := by
  rw [residual_eq_finite_cell_loss P s ha hab hN]
  have hs : (∑ k ∈ range N, cellWeight a b k * cellPenalty s k) ≤
      greenCellMoment P N a b s := by
    unfold greenCellMoment
    exact Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left
      (cell_penalty_le_green_envelope P s k) (cell_weight_nonneg a b k))
  linarith only [hs]

/-- Combine the original green-rank area estimate and the new matching
estimate on one capacity-preserving optimal allocation. -/
theorem optimal_residual_le_green_join (P : PlaceChoices) {N : ℕ}
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hN : Real.exp b < N) :
    let M := ⌊Real.exp b⌋₊ + 1
    let t := AllRanks.cut P a b M
    ∃ z ∈ cellCandidates N, ∀ s : ℝ,
      min (gross N positiveWeight a b) (gross N negativeWeight a b) -
        overlap (shiftedAllocation N z) a b ≤
      joinCost (range (M+1)) (fun i => leftScoreNet P M (t i) (t (i+1))) +
        2 * ∑ i ∈ range (M+1), blockDriftBound (t i) (t (i+1)) +
        greenCellMoment P N a b s := by
  dsimp only
  obtain ⟨z,hz,hopt⟩ := optimal_shift_residual P ha hab hN
  refine ⟨z,hz,fun s => ?_⟩
  have h1 := (hopt s).trans (residual_le_green_cell_moment P s ha hab hN)
  have h2 := TrajectoryCompatibility.area_le_marker_join_and_drift P ha hab
  dsimp only at h2
  linarith only [h1,h2]

end
end PrimeHorn.PrimePair

#print axioms PrimeHorn.PrimePair.green_anchor_le
#print axioms PrimeHorn.PrimePair.nongreen_after_last
#print axioms PrimeHorn.PrimePair.nongreen_signed_nonneg
#print axioms PrimeHorn.PrimePair.green_discrepancy_reset
#print axioms PrimeHorn.PrimePair.green_rise_bounds
#print axioms PrimeHorn.PrimePair.green_endpoint_band
#print axioms PrimeHorn.PrimePair.green_cell_crossing_band
#print axioms PrimeHorn.PrimePair.cell_penalty_le_green_envelope
#print axioms PrimeHorn.PrimePair.cell_penalty_zero_of_green_band
#print axioms PrimeHorn.PrimePair.residual_le_green_cell_moment
#print axioms PrimeHorn.PrimePair.optimal_residual_le_green_join
