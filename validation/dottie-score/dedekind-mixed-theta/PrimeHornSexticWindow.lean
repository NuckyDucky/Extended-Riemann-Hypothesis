import PrimeHornWindowBounds
import PrimeHornSexticVolume

/-! The clipped prime pulse formulas for the archived discriminant -23 reading. -/

namespace PrimeHorn

open DyadicPrimeWindow FieldTarget Finset MeasureTheory Set SuperZetaResearch.LiuComparison

noncomputable section

private theorem logWindow_eq_pulses (weight : ℕ → ℝ) {u : ℝ} {N : ℕ}
    (hN : Real.exp u < (N : ℝ)) :
    logWindow weight (1 / 2) u =
      ∑ n ∈ range N, primePulse (Real.log n) (Real.log (2 * (n : ℝ))) (weight n) u := by
  unfold logWindow window
  rw [tsum_eq_sum (s := range N), Finset.sum_mul]
  · apply Finset.sum_congr rfl
    intro n _
    by_cases h0 : n = 0
    · subst n
      simp [windowTerm, primePulse]
    have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    have harg : 0 < 2 * (n : ℝ) := mul_pos (by norm_num) hn
    have hmember : u ∈ Ioc (Real.log n) (Real.log (2 * (n : ℝ))) ↔
        Real.exp u ∈ Ioc (n : ℝ) (2 * (n : ℝ)) := by
      simp only [Set.mem_Ioc, Real.log_lt_iff_lt_exp hn, Real.le_log_iff_exp_le harg]
    by_cases hu : Real.exp u ∈ Ioc (n : ℝ) (2 * (n : ℝ))
    · rw [windowTerm, primePulse, indicator_of_mem hu, indicator_of_mem (hmember.mpr hu)]
    · rw [windowTerm, primePulse, indicator_of_notMem hu,
        indicator_of_notMem (fun h => hu (hmember.mp h)), zero_mul]
  · intro n hn
    have hle : N ≤ n := Nat.le_of_not_gt (fun hn' => hn (mem_range.mpr hn'))
    exact indicator_of_notMem (fun hu => (not_lt_of_ge (hN.le.trans
      (Nat.cast_le.mpr hle))) hu.1) _

private theorem exactTrace_eq_pulses {u b : ℝ} {N : ℕ}
    (hub : u ≤ b) (hN : Real.exp b < (N : ℝ)) :
    exactTraceReading u = ∑ n ∈ range N, primePulse (Real.log n)
      (Real.log (2 * (n : ℝ))) (discriminant23PrimeLogWeight n) u :=
  (exactTraceReading_eq u).trans
    (logWindow_eq_pulses _ ((Real.exp_le_exp.mpr hub).trans_lt hN))

private theorem signed_volume_congr {g k : ℝ → ℝ} {side a b : ℝ}
    (hg : Measurable g) (hk : Measurable k) (h : EqOn g k (Icc a b)) :
    signedDiskVolume side g a b = signedDiskVolume side k a b := by
  rw [signed_disk_volume_eq hg, signed_disk_volume_eq hk]
  apply setIntegral_congr_fun measurableSet_Icc
  intro u hu
  change max (g u) 0 = max (k u) 0
  rw [h hu]

/-- The signed difference of the two volumes for any bounded log-cutoff
interval. The integer cutoff can always be chosen above `exp b`. -/
theorem sextic_window_volume_difference {a b : ℝ} {N : ℕ}
    (hN : Real.exp b < (N : ℝ)) :
    signedDiskVolume 1 exactTraceReading a b -
        signedDiskVolume (-1) (fun u => -exactTraceReading u) a b =
      ∑ n ∈ range N, discriminant23PrimeLogWeight n *
        pulseVolume a b (Real.log n) (Real.log (2 * (n : ℝ))) := by
  let g := fun u => ∑ n ∈ range N, primePulse (Real.log n) (Real.log (2 * (n : ℝ)))
    (discriminant23PrimeLogWeight n) u
  have hg : Measurable g := Finset.measurable_sum _ fun _ _ => primePulse_measurable ..
  have hg' : Measurable (fun u => -g u) := hg.neg
  have hneg : Measurable (fun u => -exactTraceReading u) := sextic_reading_measurable.neg
  have he : EqOn exactTraceReading g (Icc a b) := fun _ hu => exactTrace_eq_pulses hu.2 hN
  rw [signed_volume_congr sextic_reading_measurable hg he,
    signed_volume_congr hneg hg' (fun u hu => congrArg Neg.neg (he hu))]
  exact pulse_sum_volume_difference (range N) a b _ _ _

/-- Upper bound for the negative disk stack on an arbitrary finite window. -/
theorem sextic_negative_volume_le_clipped {a b : ℝ} {N : ℕ}
    (hN : Real.exp b < (N : ℝ)) :
    signedDiskVolume (-1) (fun u => -exactTraceReading u) a b ≤
      ∑ n ∈ range N, max (-discriminant23PrimeLogWeight n) 0 *
        pulseVolume a b (Real.log n) (Real.log (2 * (n : ℝ))) := by
  let negativePulses := fun u => ∑ n ∈ range N, primePulse (Real.log n)
    (Real.log (2 * (n : ℝ))) (-discriminant23PrimeLogWeight n) u
  have hg : Measurable negativePulses := Finset.measurable_sum _ fun _ _ =>
    primePulse_measurable ..
  have hneg : Measurable (fun u => -exactTraceReading u) := sextic_reading_measurable.neg
  have he : EqOn (fun u => -exactTraceReading u) negativePulses (Icc a b) := by
    intro u hu
    change -exactTraceReading u = ∑ n ∈ range N, primePulse (Real.log n)
      (Real.log (2 * (n : ℝ))) (-discriminant23PrimeLogWeight n) u
    simp_rw [primePulse_neg, Finset.sum_neg_distrib]
    rw [exactTrace_eq_pulses hu.2 hN]
  rw [signed_volume_congr hneg hg he]
  exact pulse_sum_positive_volume_le (range N) (-1) a b _ _ _

/-- On an interval with no strictly interior negative entry, any
negative volume is bounded by the primes entering at or before the left cutoff. -/
theorem sextic_smaller_volume_le_carryover {a b : ℝ} {N : ℕ}
    (hN : Real.exp b < (N : ℝ))
    (hInterior : ∀ n ∈ range N, Real.exp a < (n : ℝ) → (n : ℝ) < Real.exp b →
      0 ≤ discriminant23PrimeLogWeight n) :
    min (signedDiskVolume 1 exactTraceReading a b)
        (signedDiskVolume (-1) (fun u => -exactTraceReading u) a b) ≤
      ∑ n ∈ (range N).filter (fun n : ℕ => (n : ℝ) ≤ Real.exp a),
        max (-discriminant23PrimeLogWeight n) 0 *
          pulseVolume a b (Real.log n) (Real.log (2 * (n : ℝ))) := by
  refine (min_le_right _ _).trans ((sextic_negative_volume_le_clipped hN).trans_eq ?_)
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n hn
  by_cases ha : (n : ℝ) ≤ Real.exp a
  · rw [ite_eq_left ha]
  rw [ite_eq_right ha]
  by_cases hb : (n : ℝ) < Real.exp b
  · rw [max_eq_right (neg_nonpos.mpr (hInterior n hn (lt_of_not_ge ha) hb)), zero_mul]
  have hn' : (0 : ℝ) < n := (Real.exp_pos b).trans_le (le_of_not_gt hb)
  rw [pulse_volume_eq_zero_of_entry_ge ((Real.le_log_iff_exp_le hn').mpr
    (le_of_not_gt hb)), mul_zero]

end

end PrimeHorn

#print axioms PrimeHorn.sextic_window_volume_difference
#print axioms PrimeHorn.sextic_negative_volume_le_clipped
#print axioms PrimeHorn.sextic_smaller_volume_le_carryover
