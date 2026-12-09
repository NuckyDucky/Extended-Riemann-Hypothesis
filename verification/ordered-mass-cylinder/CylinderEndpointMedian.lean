import CylinderOptimalResidual

namespace OrderedMass
open Finset
open scoped Classical
noncomputable section

/-- The crossing distance is exactly half the two endpoint deviations
minus half the interval width. -/
theorem twice_distance_eq_endpoint_abs (l h s : ℝ) (hlh : l ≤ h) :
    2 * translationDistance l h s = |s-l| + |s-h| - (h-l) := by
  unfold translationDistance
  by_cases hsl : s ≤ l
  · rw [max_eq_right (sub_nonneg.mpr hsl),
      max_eq_left (sub_nonpos.mpr (hsl.trans hlh)),
      abs_of_nonpos (sub_nonpos.mpr hsl),
      abs_of_nonpos (sub_nonpos.mpr (hsl.trans hlh))]
    ring
  · have hls : l ≤ s := le_of_not_ge hsl
    by_cases hsh : s ≤ h
    · rw [max_eq_left (sub_nonpos.mpr hls),
        max_eq_left (sub_nonpos.mpr hsh),
        abs_of_nonneg (sub_nonneg.mpr hls),
        abs_of_nonpos (sub_nonpos.mpr hsh)]
      ring
    · have hhs : h ≤ s := le_of_not_ge hsh
      rw [max_eq_left (sub_nonpos.mpr hls),
        max_eq_right (sub_nonneg.mpr hhs),
        abs_of_nonneg (sub_nonneg.mpr hls),
        abs_of_nonneg (sub_nonneg.mpr hhs)]
      ring

variable {ι : Type*}

def totalDistance (S : Finset ι) (w l h : ι → ℝ) (s : ℝ) : ℝ :=
  ∑ i ∈ S, w i * translationDistance (l i) (h i) s

def endpointMoment (S : Finset ι) (w l h : ι → ℝ) (s : ℝ) : ℝ :=
  ∑ i ∈ S, w i * (|s-l i| + |s-h i|)

def intervalWidthMoment (S : Finset ι) (w l h : ι → ℝ) : ℝ :=
  ∑ i ∈ S, w i * (h i-l i)

theorem total_distance_identity (S : Finset ι) (w l h : ι → ℝ)
    (ho : ∀ i ∈ S, l i ≤ h i) (s : ℝ) :
    2 * totalDistance S w l h s =
      endpointMoment S w l h s - intervalWidthMoment S w l h := by
  unfold totalDistance endpointMoment intervalWidthMoment
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  calc
    _ = w i * (2 * translationDistance (l i) (h i) s) := by ring
    _ = _ := by
      rw [twice_distance_eq_endpoint_abs (l i) (h i) s (ho i hi)]
      ring

theorem total_penalty_le_distance (S : Finset ι) (w c l h : ι → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (s : ℝ) :
    totalPenalty S w c l h s ≤ totalDistance S w l h s := by
  unfold totalPenalty totalDistance clippedPenalty
  exact Finset.sum_le_sum (fun i hi =>
    mul_le_mul_of_nonneg_left (min_le_right _ _) (hw i hi))

/-- Directional endpoint slopes. An endpoint at the median contributes
positively in either direction; repeated endpoints retain their weights. -/
def endpointRightSlope (x m : ℝ) : ℝ := if x ≤ m then 1 else -1

def endpointLeftSlope (x m : ℝ) : ℝ := if m ≤ x then 1 else -1

theorem abs_right_support (x m s : ℝ) (hms : m ≤ s) :
    |m-x| + (s-m)*endpointRightSlope x m ≤ |s-x| := by
  unfold endpointRightSlope
  split_ifs with hx
  · rw [abs_of_nonneg (sub_nonneg.mpr hx),
      abs_of_nonneg (sub_nonneg.mpr (hx.trans hms))]
    linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge hx))]
    linarith only [neg_le_abs (s-x)]

theorem abs_left_support (x m s : ℝ) (hsm : s ≤ m) :
    |m-x| + (m-s)*endpointLeftSlope x m ≤ |s-x| := by
  unfold endpointLeftSlope
  split_ifs with hx
  · rw [abs_of_nonpos (sub_nonpos.mpr hx),
      abs_of_nonpos (sub_nonpos.mpr (hsm.trans hx))]
    linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hx))]
    linarith only [le_abs_self (s-x)]

def endpointSlopeSum (S : Finset ι) (w l h : ι → ℝ)
    (slope : ℝ → ℝ → ℝ) (m : ℝ) : ℝ :=
  ∑ i ∈ S, w i * (slope (l i) m + slope (h i) m)

/-- A weighted median certificate: the total weight strictly above
and strictly below the selected shift are each at most half the
endpoint weight. The two directional balances express these tests. -/
def IsWeightedEndpointMedian (S : Finset ι) (w l h : ι → ℝ) (m : ℝ) : Prop :=
  0 ≤ endpointSlopeSum S w l h endpointRightSlope m ∧
  0 ≤ endpointSlopeSum S w l h endpointLeftSlope m

theorem endpoint_moment_support (S : Finset ι) (w l h : ι → ℝ)
    (m s r : ℝ) (slope : ℝ → ℝ → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i)
    (hl : ∀ i ∈ S, |m-l i| + r*slope (l i) m ≤ |s-l i|)
    (hh : ∀ i ∈ S, |m-h i| + r*slope (h i) m ≤ |s-h i|) :
    endpointMoment S w l h m + r*endpointSlopeSum S w l h slope m ≤
      endpointMoment S w l h s := by
  unfold endpointMoment endpointSlopeSum
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  calc
    _ = w i * ((|m-l i| + r*slope (l i) m) +
        (|m-h i| + r*slope (h i) m)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add (hl i hi) (hh i hi)) (hw i hi)

theorem weighted_endpoint_median_minimizes (S : Finset ι) (w l h : ι → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) {m : ℝ}
    (hm : IsWeightedEndpointMedian S w l h m) (s : ℝ) :
    endpointMoment S w l h m ≤ endpointMoment S w l h s := by
  rcases le_total m s with hms|hsm
  · have hs := endpoint_moment_support S w l h m s (s-m)
      endpointRightSlope hw
      (fun i _ => abs_right_support (l i) m s hms)
      (fun i _ => abs_right_support (h i) m s hms)
    exact (le_add_of_nonneg_right
      (mul_nonneg (sub_nonneg.mpr hms) hm.1)).trans hs
  · have hs := endpoint_moment_support S w l h m s (m-s)
      endpointLeftSlope hw
      (fun i _ => abs_left_support (l i) m s hsm)
      (fun i _ => abs_left_support (h i) m s hsm)
    exact (le_add_of_nonneg_right
      (mul_nonneg (sub_nonneg.mpr hsm) hm.2)).trans hs

theorem weighted_endpoint_median_minimizes_distance (S : Finset ι) (w l h : ι → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (ho : ∀ i ∈ S, l i ≤ h i) {m : ℝ}
    (hm : IsWeightedEndpointMedian S w l h m) (s : ℝ) :
    totalDistance S w l h m ≤ totalDistance S w l h s := by
  linarith only [weighted_endpoint_median_minimizes S w l h hw hm s,
    total_distance_identity S w l h ho m, total_distance_identity S w l h ho s]

/-- Reuse the verified clipped optimizer to obtain a finite endpoint
minimizer of the unclipped objective. Choose an auxiliary capacity
that does not clip any endpoint candidate. -/
theorem finite_distance_optimum (S : Finset ι) (w l h : ι → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (ho : ∀ i ∈ S, l i ≤ h i) :
    ∃ z ∈ shiftCandidates S l h, ∀ s : ℝ,
      totalDistance S w l h z ≤ totalDistance S w l h s := by
  let c : ι → ℝ := fun i =>
    ∑ z ∈ shiftCandidates S l h, translationDistance (l i) (h i) z
  have hd (i : ι) (z : ℝ) : 0 ≤ translationDistance (l i) (h i) z := by
    unfold translationDistance
    exact add_nonneg (le_max_left _ _) (le_max_left _ _)
  have hc : ∀ i ∈ S, 0 ≤ c i := by
    intro i _
    exact Finset.sum_nonneg (fun z _ => hd i z)
  obtain ⟨z,hz,hmin⟩ := finite_translation_optimum S w c l h hw hc ho
  have he : totalPenalty S w c l h z = totalDistance S w l h z := by
    unfold totalPenalty totalDistance clippedPenalty
    apply Finset.sum_congr rfl
    intro i _
    have hb : translationDistance (l i) (h i) z ≤ c i :=
      Finset.single_le_sum (fun q _ => hd i q) hz
    rw [min_eq_right hb]
  refine ⟨z,hz,fun s => ?_⟩
  rw [← he]
  exact (hmin s).trans (total_penalty_le_distance S w c l h hw s)

end
end OrderedMass

namespace PrimeHorn.PrimePair
open FieldTarget OrderedMass Finset
open scoped Classical
noncomputable section

def cellEndpointMoment (N : ℕ) (a b s : ℝ) : ℝ :=
  endpointMoment (range N) (cellWeight a b)
    (fun k => (cellInterval k).1) (fun k => (cellInterval k).2) s

def cellWidthMoment (N : ℕ) (a b : ℝ) : ℝ :=
  intervalWidthMoment (range N) (cellWeight a b)
    (fun k => (cellInterval k).1) (fun k => (cellInterval k).2)

def cellDistance (N : ℕ) (a b s : ℝ) : ℝ :=
  totalDistance (range N) (cellWeight a b)
    (fun k => (cellInterval k).1) (fun k => (cellInterval k).2) s

def IsCellEndpointMedian (N : ℕ) (a b m : ℝ) : Prop :=
  IsWeightedEndpointMedian (range N) (cellWeight a b)
    (fun k => (cellInterval k).1) (fun k => (cellInterval k).2) m

theorem cell_endpoint_read (s : ℝ) (k : ℕ) :
    |s-(cellInterval k).1| + |s-(cellInterval k).2| =
      |s-unshiftedDiscrepancy (k/2+1)| + |s-unshiftedDiscrepancy (k+1)| := by
  unfold cellInterval crossingInterval
  dsimp only
  rcases le_total (unshiftedDiscrepancy (k/2+1))
      (unshiftedDiscrepancy (k+1)) with h|h
  · rw [min_eq_left h,max_eq_right h]
  · rw [min_eq_right h,max_eq_left h,add_comm]

theorem cell_width_read (k : ℕ) :
    (cellInterval k).2 - (cellInterval k).1 =
      |unshiftedDiscrepancy (k+1)-unshiftedDiscrepancy (k/2+1)| := by
  unfold cellInterval crossingInterval
  dsimp only
  rcases le_total (unshiftedDiscrepancy (k/2+1))
      (unshiftedDiscrepancy (k+1)) with h|h
  · rw [min_eq_left h,max_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]
  · rw [min_eq_right h,max_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]
    ring

theorem cell_endpoint_moment_read (N : ℕ) (a b s : ℝ) :
    cellEndpointMoment N a b s =
      ∑ k ∈ range N, cellWeight a b k *
        (|s-unshiftedDiscrepancy (k/2+1)| + |s-unshiftedDiscrepancy (k+1)|) := by
  unfold cellEndpointMoment endpointMoment
  apply Finset.sum_congr rfl
  intro k _
  rw [cell_endpoint_read]

theorem cell_width_moment_read (N : ℕ) (a b : ℝ) :
    cellWidthMoment N a b =
      ∑ k ∈ range N, cellWeight a b k *
        |unshiftedDiscrepancy (k+1)-unshiftedDiscrepancy (k/2+1)| := by
  unfold cellWidthMoment intervalWidthMoment
  apply Finset.sum_congr rfl
  intro k _
  rw [cell_width_read]

theorem cell_distance_identity (N : ℕ) (a b s : ℝ) :
    2 * cellDistance N a b s =
      cellEndpointMoment N a b s - cellWidthMoment N a b :=
  total_distance_identity (range N) (cellWeight a b) _
    _ (fun k _ => cell_interval_order k) s

theorem cell_median_minimizes_distance (N : ℕ) (a b : ℝ) {m : ℝ}
    (hm : IsCellEndpointMedian N a b m) (s : ℝ) :
    cellDistance N a b m ≤ cellDistance N a b s :=
  weighted_endpoint_median_minimizes_distance (range N) (cellWeight a b) _ _
    (fun k _ => cell_weight_nonneg a b k)
    (fun k _ => cell_interval_order k) hm s

theorem residual_le_cell_distance (P : PlaceChoices) {N : ℕ} (s : ℝ)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hN : Real.exp b < N) :
    min (gross N positiveWeight a b) (gross N negativeWeight a b) -
        overlap (shiftedAllocation N s) a b ≤
      AllRanks.area P a b + cellDistance N a b s := by
  rw [residual_eq_finite_cell_loss P s ha hab hN]
  have h := total_penalty_le_distance (range N) (cellWeight a b) cellCapacity
    (fun k => (cellInterval k).1) (fun k => (cellInterval k).2)
    (fun k _ => cell_weight_nonneg a b k) s
  change (∑ k ∈ range N, cellWeight a b k * cellPenalty s k) ≤
    cellDistance N a b s at h
  exact add_le_add_left h _

/-- Exact-width correction retained in the upper estimate. This is a
bound on an actual fixed-shift allocation, not only a scalar optimizer. -/
theorem residual_le_endpoint_moment (P : PlaceChoices) {N : ℕ} (s : ℝ)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hN : Real.exp b < N) :
    min (gross N positiveWeight a b) (gross N negativeWeight a b) -
        overlap (shiftedAllocation N s) a b ≤
      AllRanks.area P a b +
        (cellEndpointMoment N a b s - cellWidthMoment N a b)/2 := by
  linarith only [residual_le_cell_distance P s ha hab hN,
    cell_distance_identity N a b s]

/-- A finite candidate realizes the best unclipped estimate, hence
provides an allocation bounded by every other unclipped estimate. -/
theorem finite_endpoint_residual_bound (P : PlaceChoices) {N : ℕ}
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hN : Real.exp b < N) :
    ∃ z ∈ cellCandidates N, ∀ s : ℝ,
      min (gross N positiveWeight a b) (gross N negativeWeight a b) -
        overlap (shiftedAllocation N z) a b ≤
      AllRanks.area P a b +
        (cellEndpointMoment N a b s - cellWidthMoment N a b)/2 := by
  obtain ⟨z,hz,hmin⟩ := finite_distance_optimum (range N) (cellWeight a b)
    (fun k => (cellInterval k).1) (fun k => (cellInterval k).2)
    (fun k _ => cell_weight_nonneg a b k) (fun k _ => cell_interval_order k)
  refine ⟨z,hz,fun s => ?_⟩
  have h : cellDistance N a b z ≤ cellDistance N a b s := hmin s
  linarith only [residual_le_cell_distance P z ha hab hN,h,
    cell_distance_identity N a b s]

end
end PrimeHorn.PrimePair

#print axioms OrderedMass.twice_distance_eq_endpoint_abs
#print axioms OrderedMass.total_distance_identity
#print axioms OrderedMass.total_penalty_le_distance
#print axioms OrderedMass.abs_right_support
#print axioms OrderedMass.abs_left_support
#print axioms OrderedMass.endpoint_moment_support
#print axioms OrderedMass.weighted_endpoint_median_minimizes
#print axioms OrderedMass.weighted_endpoint_median_minimizes_distance
#print axioms OrderedMass.finite_distance_optimum
#print axioms PrimeHorn.PrimePair.cell_endpoint_read
#print axioms PrimeHorn.PrimePair.cell_width_read
#print axioms PrimeHorn.PrimePair.cell_endpoint_moment_read
#print axioms PrimeHorn.PrimePair.cell_width_moment_read
#print axioms PrimeHorn.PrimePair.cell_distance_identity
#print axioms PrimeHorn.PrimePair.cell_median_minimizes_distance
#print axioms PrimeHorn.PrimePair.residual_le_cell_distance
#print axioms PrimeHorn.PrimePair.residual_le_endpoint_moment
#print axioms PrimeHorn.PrimePair.finite_endpoint_residual_bound
