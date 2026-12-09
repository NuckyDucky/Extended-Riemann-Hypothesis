import CylinderCrossingBand

namespace PrimeHorn.PrimePair
open FieldTarget OrderedMass Finset Set MeasureTheory
open scoped Classical
noncomputable section

/-- On the positive log axis, every integer cell has one upper active
index. Extra integer cuts are harmless even when no prime changes. -/
theorem active_hi_cell (k : ℕ) {u : ℝ} (hu : 0 < u) :
    u ∈ Set.Ioc (Real.log k) (Real.log ((k+1:ℕ):ℝ)) ↔ activeHi u = k+1 := by
  have hc : activeHi u = k+1 ↔ (k:ℝ) < Real.exp u ∧
      Real.exp u ≤ ((k+1:ℕ):ℝ) := by
    unfold activeHi
    rw [Nat.ceil_eq_iff (show k+1 ≠ 0 by omega),
      show k+1-1=k by omega]
  rw [hc]
  by_cases hk : k=0
  · subst k
    have he : 1 < Real.exp u := by
      simpa only [Real.exp_zero] using (Real.exp_lt_exp.mpr hu)
    simp [he.not_ge]
  · have hp : (0:ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    have hp' : (0:ℝ) < ((k+1:ℕ):ℝ) := by positivity
    simp only [Set.mem_Ioc, Real.log_lt_iff_lt_exp hp,
      Real.le_log_iff_exp_le hp']

theorem active_lo_of_hi (k : ℕ) (u : ℝ) (h : activeHi u = k+1) :
    activeLo u = k/2+1 := by
  have hx : (k:ℝ) < Real.exp u ∧ Real.exp u ≤ ((k+1:ℕ):ℝ) := by
    unfold activeHi at h
    rw [Nat.ceil_eq_iff (show k+1 ≠ 0 by omega),
      show k+1-1=k by omega] at h
    exact h
  have h1 : 2*(k/2) ≤ k := by omega
  have h2 : k+1 ≤ 2*(k/2+1) := by omega
  have h1' : 2*((k/2:ℕ):ℝ) ≤ (k:ℝ) := by exact_mod_cast h1
  have h2' : ((k+1:ℕ):ℝ) ≤ 2*((k/2+1:ℕ):ℝ) := by exact_mod_cast h2
  unfold activeLo
  rw [Nat.ceil_eq_iff (show k/2+1 ≠ 0 by omega),
    show k/2+1-1=k/2 by omega]
  exact ⟨by linarith [hx.1],by linarith [hx.2]⟩

def cellCapacity (k : ℕ) : ℝ :=
  min (massPrefix positiveWeight (k+1) - massPrefix positiveWeight (k/2+1))
    (massPrefix negativeWeight (k+1) - massPrefix negativeWeight (k/2+1))

def cellInterval (k : ℕ) : ℝ × ℝ := crossingInterval (k/2+1) (k+1)

def cellPenalty (s : ℝ) (k : ℕ) : ℝ :=
  min (cellCapacity k) (translationDistance (cellInterval k).1 (cellInterval k).2 s)

def cellWeight (a b : ℝ) (k : ℕ) : ℝ :=
  pulseVolume a b (Real.log k) (Real.log ((k+1:ℕ):ℝ))

theorem cell_capacity_nonneg (k : ℕ) : 0 ≤ cellCapacity k := by
  have hk : k/2+1 ≤ k+1 := by omega
  unfold cellCapacity
  exact le_min (sub_nonneg.mpr (prefix_mono positiveWeight
    (fun _p => le_max_right _ _) hk)) (sub_nonneg.mpr (prefix_mono negativeWeight
    (fun _p => le_max_right _ _) hk))

theorem cell_interval_order (k : ℕ) : (cellInterval k).1 ≤ (cellInterval k).2 := by
  unfold cellInterval crossingInterval
  exact (min_le_left _ _).trans (le_max_left _ _)

theorem cell_weight_nonneg (a b : ℝ) (k : ℕ) : 0 ≤ cellWeight a b k := by
  unfold cellWeight pulseVolume
  dsimp only
  split_ifs with h
  · apply mul_nonneg (by norm_num)
    apply sub_nonneg.mpr
    apply Real.exp_le_exp.mpr
    linarith
  · exact le_rfl

theorem matching_loss_cell {N : ℕ} (s u : ℝ) (k : ℕ)
    (hN : Real.exp u < N) (hk : activeHi u = k+1) :
    matchingLoss N s u = cellPenalty s k * Real.exp (-(1/2:ℝ)*u) := by
  rw [matching_loss_geometry s u hN, crossing_distance_read]
  unfold activeCapacity cellPenalty cellCapacity cellInterval
  rw [active_lo_of_hi k u hk, hk]
  have hw : translatedPrefix negativeWeight s (k+1) -
      translatedPrefix negativeWeight s (k/2+1) =
      massPrefix negativeWeight (k+1) - massPrefix negativeWeight (k/2+1) := by
    unfold translatedPrefix
    ring
  rw [hw]

theorem matching_loss_cell_sum {N : ℕ} (s u : ℝ) (hu : 0 < u)
    (hN : Real.exp u < N) :
    matchingLoss N s u =
      ∑ k ∈ range N, primePulse (Real.log k) (Real.log ((k+1:ℕ):ℝ))
        (cellPenalty s k) u := by
  let k := activeHi u - 1
  have hpos : 0 < activeHi u := Nat.ceil_pos.mpr (Real.exp_pos u)
  have hk : activeHi u = k+1 := by dsimp [k]; omega
  have htop : activeHi u ≤ N := Nat.ceil_le.mpr hN.le
  have hkr : k ∈ range N := mem_range.mpr (by omega)
  calc
    _ = primePulse (Real.log k) (Real.log ((k+1:ℕ):ℝ)) (cellPenalty s k) u := by
      rw [matching_loss_cell s u k hN hk]
      unfold primePulse
      rw [Set.indicator_of_mem ((active_hi_cell k hu).mpr hk)]
    _ = _ := by
      symm
      apply Finset.sum_eq_single k
      · intro j _hj hjk
        have hm : u ∉ Set.Ioc (Real.log j) (Real.log ((j+1:ℕ):ℝ)) := by
          intro huj
          have hj := (active_hi_cell j hu).mp huj
          omega
        unfold primePulse
        rw [Set.indicator_of_notMem hm]
      · intro hn
        exact (hn hkr).elim

/-- Exact integration on the original finite prime window. The all-integer
partition is a refinement of the prime entry/exit partition. -/
theorem matching_loss_event_integral {N : ℕ} (s : ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hN : Real.exp b < N) :
    (∫ u in Set.Ioc a b, matchingLoss N s u) =
      ∑ k ∈ range N, cellWeight a b k * cellPenalty s k := by
  calc
    _ = ∫ u in Set.Ioc a b, ∑ k ∈ range N,
          primePulse (Real.log k) (Real.log ((k+1:ℕ):ℝ)) (cellPenalty s k) u := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro u hu
      exact matching_loss_cell_sum s u (ha.trans_lt hu.1)
        ((Real.exp_le_exp.mpr hu.2).trans_lt hN)
    _ = _ := by
      rw [pulse_sum_integral_eq (range N) a b (fun k => Real.log k)
        (fun k => Real.log ((k+1:ℕ):ℝ)) (cellPenalty s)]
      unfold cellWeight
      apply sum_congr rfl
      intro k _
      exact mul_comm _ _

theorem residual_eq_finite_cell_loss (P : PlaceChoices) {N : ℕ} (s : ℝ)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hN : Real.exp b < N) :
    min (gross N positiveWeight a b) (gross N negativeWeight a b) -
      overlap (shiftedAllocation N s) a b =
      AllRanks.area P a b + ∑ k ∈ range N, cellWeight a b k * cellPenalty s k := by
  rw [residual_eq_area_add_matching_loss P s ha hab hN,
    matching_loss_event_integral s ha hN]

end
end PrimeHorn.PrimePair
#print axioms PrimeHorn.PrimePair.active_hi_cell
#print axioms PrimeHorn.PrimePair.active_lo_of_hi
#print axioms PrimeHorn.PrimePair.cell_capacity_nonneg
#print axioms PrimeHorn.PrimePair.cell_interval_order
#print axioms PrimeHorn.PrimePair.cell_weight_nonneg
#print axioms PrimeHorn.PrimePair.matching_loss_cell
#print axioms PrimeHorn.PrimePair.matching_loss_cell_sum
#print axioms PrimeHorn.PrimePair.matching_loss_event_integral
#print axioms PrimeHorn.PrimePair.residual_eq_finite_cell_loss
