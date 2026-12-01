import PrimeHornVolume
import PrimeHornFrobenius
import Mathlib.Tactic.Linarith

/-! Closed-form arithmetic for a finite collection of weighted prime pulses.
The axial coordinate is the logarithm of the cutoff. -/

namespace PrimeHorn

open Finset MeasureTheory Set

noncomputable section

/-- The normalized reading from one prime with log entry and exit times
`left` and `right`. The pulse is active on `(left, right]`. -/
def primePulse (left right weight : ℝ) (u : ℝ) : ℝ :=
  (Ioc left right).indicator (fun t => weight * Real.exp (-(1 / 2 : ℝ) * t)) u

/-- The volume per unit of weight, clipped to the intersection of the
prime's active interval and the integration window. -/
def pulseVolume (a b left right : ℝ) : ℝ :=
  let l := max a left
  let r := min b right
  if l < r then 2 * (Real.exp (-(1 / 2 : ℝ) * l) - Real.exp (-(1 / 2 : ℝ) * r)) else 0

theorem pulse_volume_eq_zero_of_entry_ge {a b left right : ℝ} (h : b ≤ left) :
    pulseVolume a b left right = 0 := by
  have hClip : min b right ≤ max a left :=
    (min_le_left _ _).trans (h.trans (le_max_right _ _))
  simp [pulseVolume, not_lt_of_ge hClip]

private theorem decay_integral_Ioc (a b : ℝ) :
    (∫ u in Ioc a b, Real.exp (-(1 / 2 : ℝ) * u)) =
      if a < b then 2 * (Real.exp (-(1 / 2 : ℝ) * a) -
        Real.exp (-(1 / 2 : ℝ) * b)) else 0 := by
  by_cases hab : a < b
  · rw [ite_eq_left hab]
    have h := signed_volume_exp_cell 1 1 hab.le
    rw [signed_disk_volume_eq (by fun_prop)] at h
    simp only [one_mul, max_eq_left (Real.exp_pos _).le, max_eq_left zero_le_one, mul_one,
      integral_Icc_eq_integral_Ioc] at h
    exact h
  · rw [ite_eq_right hab, Ioc_eq_empty_of_le (le_of_not_gt hab), setIntegral_empty]

theorem prime_pulse_integral_eq (a b left right weight : ℝ) :
    (∫ u in Ioc a b, primePulse left right weight u) = weight * pulseVolume a b left right := by
  unfold primePulse
  rw [setIntegral_indicator measurableSet_Ioc]
  have hClip : Ioc a b ∩ Ioc left right = Ioc (max a left) (min b right) := by
    ext u
    simp only [mem_inter_iff, Set.mem_Ioc, max_lt_iff, le_min_iff]
    tauto
  rw [hClip, integral_const_mul, decay_integral_Ioc]
  rfl

theorem primePulse_measurable (left right weight : ℝ) :
    Measurable (primePulse left right weight) :=
  (by fun_prop : Measurable (fun u : ℝ => weight * Real.exp (-(1 / 2 : ℝ) * u))).indicator
    measurableSet_Ioc

theorem primePulse_neg (left right weight u : ℝ) :
    primePulse left right (-weight) u = -primePulse left right weight u := by
  by_cases h : u ∈ Ioc left right
  · simp only [primePulse, indicator_of_mem h, neg_mul]
  · simp only [primePulse, indicator_of_notMem h, neg_zero]

private theorem primePulse_integrableOn (a b left right weight : ℝ) :
    IntegrableOn (primePulse left right weight) (Ioc a b) := by
  apply IntegrableOn.indicator _ measurableSet_Ioc
  have hc : Continuous (fun u : ℝ => weight * Real.exp (-(1 / 2 : ℝ) * u)) := by fun_prop
  exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self

theorem pulse_sum_integral_eq {ι : Type*} (s : Finset ι) (a b : ℝ)
    (left right weight : ι → ℝ) :
    (∫ u in Ioc a b, ∑ i ∈ s, primePulse (left i) (right i) (weight i) u) =
      ∑ i ∈ s, weight i * pulseVolume a b (left i) (right i) := by
  rw [integral_finsetSum s (fun i _ => primePulse_integrableOn a b (left i) (right i) (weight i))]
  simp only [prime_pulse_integral_eq]

private theorem positivePart_integrableOn {g : ℝ → ℝ} {a b : ℝ}
    (hg : Measurable g) (hi : IntegrableOn g (Ioc a b)) :
    IntegrableOn (fun u => max (g u) 0) (Ioc a b) := by
  refine Integrable.mono hi (hg.max measurable_const).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun u => ?_
  rw [Real.norm_of_nonneg (le_max_right _ _), Real.norm_eq_abs]
  exact max_le (le_abs_self _) (abs_nonneg _)

/-- The signed volume of a batch of pulses is a closed finite sum,
even when many entries and exits lie inside the integration window. -/
theorem pulse_sum_volume_difference {ι : Type*} (s : Finset ι) (a b : ℝ)
    (left right weight : ι → ℝ) :
    let g := fun u => ∑ i ∈ s, primePulse (left i) (right i) (weight i) u
    signedDiskVolume 1 g a b - signedDiskVolume (-1) (fun u => -g u) a b =
      ∑ i ∈ s, weight i * pulseVolume a b (left i) (right i) := by
  dsimp only
  let g := fun u => ∑ i ∈ s, primePulse (left i) (right i) (weight i) u
  change signedDiskVolume 1 g a b - signedDiskVolume (-1) (fun u => -g u) a b = _
  have hg : Measurable g := Finset.measurable_sum _ fun i _ =>
    primePulse_measurable (left i) (right i) (weight i)
  have hn : Measurable (fun u => -g u) := hg.neg
  have hi : IntegrableOn g (Ioc a b) := integrable_finsetSum _ fun i _ =>
    primePulse_integrableOn a b (left i) (right i) (weight i)
  rw [signed_disk_volume_eq hg, signed_disk_volume_eq hn, integral_Icc_eq_integral_Ioc,
    integral_Icc_eq_integral_Ioc, ← integral_sub (positivePart_integrableOn hg hi)
      (positivePart_integrableOn hn hi.neg)]
  calc
    _ = ∫ u in Ioc a b, g u := by
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun u => ?_
      change max (g u) 0 - max (-g u) 0 = g u
      by_cases hu : 0 ≤ g u
      · rw [max_eq_left hu, max_eq_right (neg_nonpos.mpr hu), sub_zero]
      · have hu' := le_of_not_ge hu
        rw [max_eq_right hu', max_eq_left (neg_nonneg.mpr hu'), zero_sub, neg_neg]
    _ = _ := pulse_sum_integral_eq s a b left right weight

/-- A one-sided closed-form bound by dropping pulses of the opposite sign. -/
theorem pulse_sum_positive_volume_le {ι : Type*} (s : Finset ι) (side a b : ℝ)
    (left right weight : ι → ℝ) :
    signedDiskVolume side (fun u => ∑ i ∈ s, primePulse (left i) (right i) (weight i) u) a b ≤
      ∑ i ∈ s, max (weight i) 0 * pulseVolume a b (left i) (right i) := by
  let g := fun u => ∑ i ∈ s, primePulse (left i) (right i) (weight i) u
  let h := fun u => ∑ i ∈ s, primePulse (left i) (right i) (max (weight i) 0) u
  have hg : Measurable g := Finset.measurable_sum _ fun i _ =>
    primePulse_measurable (left i) (right i) (weight i)
  have hi : IntegrableOn g (Ioc a b) := integrable_finsetSum _ fun i _ =>
    primePulse_integrableOn a b (left i) (right i) (weight i)
  have hj : IntegrableOn h (Ioc a b) := integrable_finsetSum _ fun i _ =>
    primePulse_integrableOn a b (left i) (right i) (max (weight i) 0)
  rw [signed_disk_volume_eq hg, integral_Icc_eq_integral_Ioc,
    ← pulse_sum_integral_eq s a b left right (fun i => max (weight i) 0)]
  apply integral_mono (positivePart_integrableOn hg hi) hj
  intro u
  have hp (v w : ℝ) (hvw : v ≤ w) (l r : ℝ) : primePulse l r v u ≤ primePulse l r w u := by
    by_cases hu : u ∈ Ioc l r
    · simp only [primePulse, indicator_of_mem hu]
      exact mul_le_mul_of_nonneg_right hvw (Real.exp_pos _).le
    · simp only [primePulse, indicator_of_notMem hu, le_refl]
  apply max_le
  · exact Finset.sum_le_sum fun i _ => hp _ _ (le_max_left _ _) _ _
  · apply Finset.sum_nonneg
    intro i _
    simpa [primePulse] using hp 0 (max (weight i) 0) (le_max_right _ _) (left i) (right i)

/-- The cost of joining blocks is the smaller of the total excesses left
over in the two signs after taking each block's local minimum. -/
theorem min_sum_eq_sum_min_add_excess {ι : Type*} (s : Finset ι) (p n : ι → ℝ) :
    min (∑ i ∈ s, p i) (∑ i ∈ s, n i) =
      (∑ i ∈ s, min (p i) (n i)) +
        min (∑ i ∈ s, max (p i - n i) 0) (∑ i ∈ s, max (n i - p i) 0) := by
  have hp (x y : ℝ) : x = min x y + max (x - y) 0 := by
    rcases le_total x y with h | h
    · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), add_zero]
    · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]
      ring
  have hpos : (∑ i ∈ s, p i) =
      (∑ i ∈ s, min (p i) (n i)) + ∑ i ∈ s, max (p i - n i) 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => hp (p i) (n i)
  have hneg : (∑ i ∈ s, n i) =
      (∑ i ∈ s, min (p i) (n i)) + ∑ i ∈ s, max (n i - p i) 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [min_comm (p i) (n i)]; exact hp (n i) (p i)
  rw [hpos, hneg, add_min]

/-- Two inverse turns and two identical swaps both return every slot.
The orders give different arithmetic weights even before the logarithms. -/
theorem equal_return_different_weight :
    (∀ n, Move.reverseTurn.mapSlot (Move.turn.mapSlot n) = n ∧
      Move.swap.mapSlot (Move.swap.mapSlot n) = n) ∧
    Move.turn.coefficient + Move.reverseTurn.coefficient = 2 ∧
    Move.swap.coefficient + Move.swap.coefficient = 0 := by
  decide +kernel

end

end PrimeHorn

#print axioms PrimeHorn.prime_pulse_integral_eq
#print axioms PrimeHorn.pulse_sum_volume_difference
#print axioms PrimeHorn.pulse_sum_positive_volume_le
#print axioms PrimeHorn.pulse_volume_eq_zero_of_entry_ge
#print axioms PrimeHorn.min_sum_eq_sum_min_add_excess
#print axioms PrimeHorn.equal_return_different_weight
