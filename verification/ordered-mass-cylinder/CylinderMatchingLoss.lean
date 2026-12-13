import CylinderMassResidual

namespace OrderedMass
noncomputable section

/-- Distance from zero to the interval joining the two signed endpoint
discrepancies. No assumption about their signs. -/
def intervalDistance (a b c d : ℝ) : ℝ :=
  max 0 (min (a-c) (b-d)) + max 0 (min (c-a) (d-b))

theorem interval_distance_nonneg (a b c d : ℝ) :
    0 ≤ intervalDistance a b c d :=
  add_nonneg (le_max_left _ _) (le_max_left _ _)

set_option maxHeartbeats 4000000 in
theorem loss_eq_clipped_distance {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    min (b-a) (d-c) - mass a b c d =
      min (min (b-a) (d-c)) (intervalDistance a b c d) := by
  simp only [mass, intervalDistance, min_def, max_def]
  split_ifs <;> linarith

theorem distance_zero_of_crossing {a b c d : ℝ}
    (h : (a ≤ c ∧ d ≤ b) ∨ (c ≤ a ∧ b ≤ d)) :
    intervalDistance a b c d = 0 := by
  rcases h with ⟨hac,hdb⟩ | ⟨hca,hbd⟩
  · have h1 : min (a-c) (b-d) ≤ 0 :=
      (min_le_left _ _).trans (sub_nonpos.mpr hac)
    have h2 : min (c-a) (d-b) ≤ 0 :=
      (min_le_right _ _).trans (sub_nonpos.mpr hdb)
    simp [intervalDistance, max_eq_left h1, max_eq_left h2]
  · have h1 : min (a-c) (b-d) ≤ 0 :=
      (min_le_right _ _).trans (sub_nonpos.mpr hbd)
    have h2 : min (c-a) (d-b) ≤ 0 :=
      (min_le_left _ _).trans (sub_nonpos.mpr hca)
    simp [intervalDistance, max_eq_left h1, max_eq_left h2]

theorem weighted_min (x y k : ℝ) (hk : 0 ≤ k) :
    min (x*k) (y*k) = min x y*k := by
  rcases le_total x y with h|h
  · rw [min_eq_left (mul_le_mul_of_nonneg_right h hk), min_eq_left h]
  · rw [min_eq_right (mul_le_mul_of_nonneg_right h hk), min_eq_right h]

end
end OrderedMass

namespace PrimeHorn.PrimePair
open FieldTarget OrderedMass Finset Set MeasureTheory SuperZetaResearch.LiuComparison
open private exactTrace_eq_pulses from PrimeHornSexticWindow
noncomputable section

private def unitPulse (l r u : ℝ) := primePulse l r 1 u

private theorem pulse_factor (l r w u : ℝ) :
    primePulse l r w u = w * unitPulse l r u := by
  by_cases h : u ∈ Set.Ioc l r <;> simp [unitPulse, primePulse,h]

/-- Identify the two raw pulse sums with the actual sextic trace. -/
theorem trace_eq_side_difference {N : ℕ} {u b : ℝ} (hub : u ≤ b)
    (hN : Real.exp b < N) :
    exactTraceReading u = sidePulse N positiveWeight u - sidePulse N negativeWeight u := by
  rw [exactTrace_eq_pulses hub hN]
  simp only [sidePulse, ← Finset.sum_sub_distrib, pulse_factor]
  apply Finset.sum_congr rfl
  intro p _
  rw [← sub_mul]
  by_cases hw : 0 ≤ discriminant23PrimeLogWeight p
  · simp [positiveWeight, negativeWeight, hw, neg_nonpos.mpr hw]
  · have hn := le_of_not_ge hw
    simp [positiveWeight, negativeWeight, hn, neg_nonneg.mpr hn]

/-- Difference between locally available cancellation and the actual fixed
allocation. On the window this is nonnegative; its definition uses the
original exactTraceReading, not an independent arithmetic signal. -/
def matchingLoss (N : ℕ) (s u : ℝ) : ℝ :=
  sidePulse N positiveWeight u - max (exactTraceReading u) 0 -
    pairedPulse (shiftedAllocation N s) u

theorem matching_loss_eq_min {N : ℕ} (s u : ℝ) (hN : Real.exp u < N) :
    matchingLoss N s u =
      min (sidePulse N positiveWeight u) (sidePulse N negativeWeight u) -
        pairedPulse (shiftedAllocation N s) u := by
  unfold matchingLoss
  rw [trace_eq_side_difference (le_refl u) hN]
  rcases le_total (sidePulse N positiveWeight u) (sidePulse N negativeWeight u) with h|h
  · rw [max_eq_right (sub_nonpos.mpr h), min_eq_left h, sub_zero]
  · rw [max_eq_left (sub_nonneg.mpr h), min_eq_right h]
    ring

theorem matching_loss_eq_negative {N : ℕ} (s u : ℝ) (hN : Real.exp u < N) :
    matchingLoss N s u = sidePulse N negativeWeight u -
      max (-exactTraceReading u) 0 - pairedPulse (shiftedAllocation N s) u := by
  rw [matching_loss_eq_min s u hN, trace_eq_side_difference (le_refl u) hN]
  rcases le_total (sidePulse N positiveWeight u) (sidePulse N negativeWeight u) with h|h
  · rw [min_eq_left h, max_eq_left (neg_nonneg.mpr (sub_nonpos.mpr h))]
    ring
  · rw [min_eq_right h, max_eq_right (neg_nonpos.mpr (sub_nonneg.mpr h)), sub_zero]

def activeCapacity (s u : ℝ) : ℝ :=
  min (massPrefix positiveWeight (activeHi u) - massPrefix positiveWeight (activeLo u))
    (translatedPrefix negativeWeight s (activeHi u) - translatedPrefix negativeWeight s (activeLo u))

def crossingDistance (s u : ℝ) : ℝ :=
  intervalDistance (massPrefix positiveWeight (activeLo u))
    (massPrefix positiveWeight (activeHi u))
    (translatedPrefix negativeWeight s (activeLo u))
    (translatedPrefix negativeWeight s (activeHi u))

/-- Exact local price of requiring one constant translation. The distance
is clipped by the smaller available mass, also covering disjoint supports. -/
theorem matching_loss_geometry {N : ℕ} (s u : ℝ) (hN : Real.exp u < N) :
    matchingLoss N s u =
      min (activeCapacity s u) (crossingDistance s u) * Real.exp (-(1/2:ℝ)*u) := by
  rw [matching_loss_eq_min s u hN, side_pulse_pointwise _ _ hN,
    side_pulse_pointwise _ _ hN, shifted_pulse_pointwise _ _ hN]
  have hw :
      massPrefix negativeWeight (activeHi u) - massPrefix negativeWeight (activeLo u) =
      translatedPrefix negativeWeight s (activeHi u) -
        translatedPrefix negativeWeight s (activeLo u) := by
    unfold translatedPrefix
    ring
  rw [hw, weighted_min _ _ _ (Real.exp_pos _).le, ← sub_mul]
  unfold activeCapacity crossingDistance
  rw [loss_eq_clipped_distance
    (prefix_mono positiveWeight (fun _p => le_max_right _ _) (active_order u))
    (translated_mono negativeWeight (fun _p => le_max_right _ _) s (active_order u))]

theorem matching_loss_nonneg {N : ℕ} (s u : ℝ) (hN : Real.exp u < N) :
    0 ≤ matchingLoss N s u := by
  rw [matching_loss_geometry s u hN]
  apply mul_nonneg _ (Real.exp_pos _).le
  apply le_min
  · unfold activeCapacity
    exact le_min (sub_nonneg.mpr
      (prefix_mono positiveWeight (fun _p => le_max_right _ _) (active_order u)))
      (sub_nonneg.mpr
        (translated_mono negativeWeight (fun _p => le_max_right _ _) s (active_order u)))
  · exact interval_distance_nonneg _ _ _ _

/-- A fixed translation between the two unshifted signed prefixes fully
matches the smaller active side. Crossing is a local condition only. -/
theorem matching_loss_zero_of_crossing {N : ℕ} (s u : ℝ) (hN : Real.exp u < N)
    (h : (massDiscrepancy s (activeLo u) ≤ 0 ∧
          0 ≤ massDiscrepancy s (activeHi u)) ∨
         (0 ≤ massDiscrepancy s (activeLo u) ∧
          massDiscrepancy s (activeHi u) ≤ 0)) :
    matchingLoss N s u = 0 := by
  have hdist : crossingDistance s u = 0 := by
    unfold crossingDistance
    apply distance_zero_of_crossing
    unfold massDiscrepancy at h
    rcases h with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · exact Or.inl ⟨sub_nonpos.mp h1,sub_nonneg.mp h2⟩
    · exact Or.inr ⟨sub_nonneg.mp h1,sub_nonpos.mp h2⟩
  have hc : 0 ≤ activeCapacity s u := by
    unfold activeCapacity
    exact le_min (sub_nonneg.mpr
      (prefix_mono positiveWeight (fun _p => le_max_right _ _) (active_order u)))
      (sub_nonneg.mpr
        (translated_mono negativeWeight (fun _p => le_max_right _ _) s (active_order u)))
  rw [matching_loss_geometry s u hN, hdist, min_eq_right hc, zero_mul]

private theorem integral_three_sub (f g h : ℝ → ℝ) (a b : ℝ)
    (hf : IntegrableOn f (Set.Ioc a b)) (hg : IntegrableOn g (Set.Ioc a b))
    (hh : IntegrableOn h (Set.Ioc a b)) :
    (∫ u in Set.Ioc a b, f u - g u - h u) =
      (∫ u in Set.Ioc a b, f u) - (∫ u in Set.Ioc a b, g u) -
        (∫ u in Set.Ioc a b, h u) := by
  calc
    _ = (∫ u in Set.Ioc a b, f u-g u) - (∫ u in Set.Ioc a b, h u) :=
      integral_sub (f := fun u => f u-g u) (g := h) (hf.sub hg) hh
    _ = _ := by rw [integral_sub hf hg]

/-- The residual separates exactly into our already established joined
cylinder area and the cost of the fixed matching. No asymptotic premise. -/
theorem residual_eq_area_add_matching_loss (P : PlaceChoices) {N : ℕ}
    (s : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hN : Real.exp b < N) :
    min (gross N positiveWeight a b) (gross N negativeWeight a b) -
      overlap (shiftedAllocation N s) a b =
    AllRanks.area P a b + ∫ u in Set.Ioc a b, matchingLoss N s u := by
  have hp := side_pulse_integrable N positiveWeight a b
  have hn := side_pulse_integrable N negativeWeight a b
  have hm := pair_pulse_integrable (shiftedAllocation N s) a b
  have hpos := sextic_side_integrable sextic_reading_measurable (fun _u => rfl) (b := b) ha
  have hnegM : Measurable (fun u : ℝ => -exactTraceReading u) :=
    sextic_reading_measurable.neg
  have hneg := sextic_side_integrable
    (g := fun u : ℝ => -exactTraceReading u) hnegM
    (fun u => abs_neg (exactTraceReading u)) (b := b) ha
  have hposI : (∫ u in Set.Ioc a b, max (exactTraceReading u) 0) = posBlock a b := by
    unfold posBlock
    rw [signed_disk_volume_eq sextic_reading_measurable, integral_Icc_eq_integral_Ioc]
  have hnegI : (∫ u in Set.Ioc a b, max (-exactTraceReading u) 0) = negBlock a b := by
    unfold negBlock
    rw [signed_disk_volume_eq (g := fun u : ℝ => -exactTraceReading u) hnegM,
      integral_Icc_eq_integral_Ioc]
  have hP : (∫ u in Set.Ioc a b, matchingLoss N s u) =
      gross N positiveWeight a b - posBlock a b - overlap (shiftedAllocation N s) a b := by
    unfold matchingLoss
    rw [integral_three_sub _ _ _ a b hp hpos hm, side_pulse_integral, hposI,
      paired_pulse_integral]
  have hM : (∫ u in Set.Ioc a b, matchingLoss N s u) =
      gross N negativeWeight a b - negBlock a b - overlap (shiftedAllocation N s) a b := by
    calc
      _ = ∫ u in Set.Ioc a b, sidePulse N negativeWeight u -
          max (-exactTraceReading u) 0 - pairedPulse (shiftedAllocation N s) u := by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro u hu
        exact matching_loss_eq_negative s u ((Real.exp_le_exp.mpr hu.2).trans_lt hN)
      _ = _ := by
        rw [integral_three_sub (sidePulse N negativeWeight)
          (fun u => max (-exactTraceReading u) 0)
          (pairedPulse (shiftedAllocation N s)) a b hn hneg hm,
          side_pulse_integral, hnegI, paired_pulse_integral]
  have hgp : gross N positiveWeight a b = posBlock a b +
      (overlap (shiftedAllocation N s) a b + ∫ u in Set.Ioc a b, matchingLoss N s u) := by
    linarith [hP]
  have hgn : gross N negativeWeight a b = negBlock a b +
      (overlap (shiftedAllocation N s) a b + ∫ u in Set.Ioc a b, matchingLoss N s u) := by
    linarith [hM]
  rw [AllRanks.area_eq_full_window P ha hab, hgp, hgn, min_add_add_right]
  ring

theorem integrated_matching_loss_nonneg (P : PlaceChoices) {N : ℕ} (s : ℝ)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hN : Real.exp b < N) :
    0 ≤ ∫ u in Set.Ioc a b, matchingLoss N s u := by
  linarith [area_add_overlap_le (shiftedAllocation N s) P ha hab hN,
    residual_eq_area_add_matching_loss P s ha hab hN]

end
end PrimeHorn.PrimePair
#print axioms OrderedMass.interval_distance_nonneg
#print axioms OrderedMass.loss_eq_clipped_distance
#print axioms OrderedMass.distance_zero_of_crossing
#print axioms OrderedMass.weighted_min
#print axioms PrimeHorn.PrimePair.trace_eq_side_difference
#print axioms PrimeHorn.PrimePair.matching_loss_eq_min
#print axioms PrimeHorn.PrimePair.matching_loss_eq_negative
#print axioms PrimeHorn.PrimePair.matching_loss_geometry
#print axioms PrimeHorn.PrimePair.matching_loss_nonneg
#print axioms PrimeHorn.PrimePair.matching_loss_zero_of_crossing
#print axioms PrimeHorn.PrimePair.residual_eq_area_add_matching_loss
#print axioms PrimeHorn.PrimePair.integrated_matching_loss_nonneg
