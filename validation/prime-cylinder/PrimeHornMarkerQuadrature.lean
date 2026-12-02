import PrimeHornCrossingGaps

/-! Estimate the join cost on a finite partition from the signed scores at
its left cutoffs. The error charges drift inside each block. -/
namespace PrimeHorn

open FieldTarget Finset MeasureTheory Set SuperZetaResearch.LiuComparison
open private exactTrace_eq_pulses from PrimeHornSexticWindow
open private primePulse_integrableOn from PrimeHornWindowBounds

noncomputable section

private theorem positivePart_le_of_abs_sub {x y e : ℝ} (h : |x - y| ≤ e) :
    max x 0 ≤ max y 0 + e :=
  max_le (by linarith [(abs_le.mp h).2, le_max_left y 0])
    (add_nonneg (le_max_right y 0) ((abs_nonneg _).trans h))

theorem joinCost_le_of_block_errors {ι : Type*} (s : Finset ι) (d r e : ι → ℝ)
    (h : ∀ j ∈ s, |d j - r j| ≤ e j) :
    joinCost s d ≤ joinCost s r + ∑ j ∈ s, e j := by
  have hp : (∑ j ∈ s, max (d j) 0) ≤ (∑ j ∈ s, max (r j) 0) + ∑ j ∈ s, e j := by
    rw [← Finset.sum_add_distrib]
    exact sum_le_sum fun j hj => positivePart_le_of_abs_sub (h j hj)
  have hn : (∑ j ∈ s, max (-d j) 0) ≤ (∑ j ∈ s, max (-r j) 0) + ∑ j ∈ s, e j := by
    rw [← Finset.sum_add_distrib]
    apply sum_le_sum
    intro j hj
    apply positivePart_le_of_abs_sub
    rw [show -d j - -r j = -(d j - r j) by ring, abs_neg]
    exact h j hj
  unfold joinCost
  rcases le_total (∑ j ∈ s, max (r j) 0) (∑ j ∈ s, max (-r j) 0) with h' | h'
  · rw [min_eq_left h']
    exact (min_le_left _ _).trans hp
  · rw [min_eq_right h']
    exact (min_le_right _ _).trans hn

theorem joinCost_abs_sub_le_of_block_errors {ι : Type*} (s : Finset ι) (d r e : ι → ℝ)
    (h : ∀ j ∈ s, |d j - r j| ≤ e j) :
    |joinCost s d - joinCost s r| ≤ ∑ j ∈ s, e j := by
  have h₁ := joinCost_le_of_block_errors s d r e h
  have h₂ := joinCost_le_of_block_errors s r d e (fun j hj => by
    rw [abs_sub_comm]
    exact h j hj)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Use the raw score at the left cutoff throughout this block. -/
def leftScoreNet (places : PlaceChoices) (N : ℕ) (a b : ℝ) : ℝ :=
  shellSum true places N a * pulseVolume a b a b

/-- Charge the largest possible raw change inside the block, with the
largest normalization weight on the block. -/
def blockDriftBound (a b : ℝ) : ℝ :=
  (b - a) * (((⌈Real.exp b⌉₊ - ⌈Real.exp a⌉₊ : ℕ) : ℝ) *
    (2 * b) * Real.exp (-(1 / 2 : ℝ) * a))

private theorem paintedBlockNet_eq_integral (places : PlaceChoices) {a b : ℝ} {N : ℕ}
    (hN : Real.exp b < (N : ℝ)) :
    paintedBlockNet (paintedPath (sexticStep places)) N a b =
      ∫ u in Ioc a b, exactTraceReading u := by
  calc
    _ = ∫ u in Ioc a b, ∑ p ∈ range N, primePulse
        (Real.log p) (Real.log (2 * (p : ℝ))) (discriminant23PrimeLogWeight p) u := by
      simp only [paintedBlockNet, sextic_path_weight, pulse_sum_integral_eq]
    _ = _ := setIntegral_congr_fun measurableSet_Ioc fun u hu =>
      (exactTrace_eq_pulses (mem_Ioc.mp hu).2 hN).symm

private theorem leftScoreNet_eq_integral (places : PlaceChoices) (N : ℕ) (a b : ℝ) :
    leftScoreNet places N a b =
      ∫ u in Ioc a b, shellSum true places N a * Real.exp (-(1 / 2 : ℝ) * u) := by
  rw [leftScoreNet, ← prime_pulse_integral_eq]
  exact setIntegral_congr_fun measurableSet_Ioc fun u hu => indicator_of_mem hu _

theorem painted_net_abs_sub_leftScore_le (places : PlaceChoices) {a b : ℝ} {N : ℕ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hN : Real.exp b < (N : ℝ)) :
    |paintedBlockNet (paintedPath (sexticStep places)) N a b -
      leftScoreNet places N a b| ≤ blockDriftBound a b := by
  let E (u : ℝ) := Real.exp (-(1 / 2 : ℝ) * u)
  let S := shellSum true places N a
  let C := (((⌈Real.exp b⌉₊ - ⌈Real.exp a⌉₊ : ℕ) : ℝ) * (2 * b) * E a)
  let diff (u : ℝ) := exactTraceReading u - S * E u
  have hAt : IntegrableOn (fun u => S * E u) (Ioc a b) :=
    (show Continuous (fun u => S * E u) by unfold E; fun_prop).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hReal : IntegrableOn exactTraceReading (Ioc a b) := by
    refine (integrable_finsetSum (range N) (fun p _ => primePulse_integrableOn a b
      (Real.log p) (Real.log (2 * (p : ℝ))) (discriminant23PrimeLogWeight p))).congr ?_
    exact (ae_restrict_iff' measurableSet_Ioc).2
      (Filter.Eventually.of_forall fun u hu => (exactTrace_eq_pulses hu.2 hN).symm)
  have hi : IntegrableOn diff (Ioc a b) := hReal.sub hAt
  have point (u : ℝ) (hu : u ∈ Ioc a b) : |diff u| ≤ C := by
    have hau := (mem_Ioc.mp hu).1.le
    have hub := (mem_Ioc.mp hu).2
    have hu0 := ha.trans hau
    have hNu := (Real.exp_le_exp.mpr hub).trans_lt hN
    have hr := shellSum_reading true places hNu
    change exactTraceReading u = shellSum true places N u * E u at hr
    dsimp only [diff]
    rw [hr, ← sub_mul, abs_mul, abs_of_nonneg (show 0 ≤ E u from (Real.exp_pos _).le)]
    have hGap : ((⌈Real.exp u⌉₊ - ⌈Real.exp a⌉₊ : ℕ) : ℝ) ≤
        ((⌈Real.exp b⌉₊ - ⌈Real.exp a⌉₊ : ℕ) : ℝ) :=
      Nat.cast_le.mpr (Nat.sub_le_sub_right (Nat.ceil_mono (Real.exp_le_exp.mpr hub)) _)
    exact mul_le_mul
      ((raw_displacement_abs_le places N hau hu0).trans
        (mul_le_mul hGap (by linarith) (by linarith) (by positivity)))
      (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le
      (mul_nonneg (Nat.cast_nonneg _) (by linarith))
  rw [paintedBlockNet_eq_integral places hN, leftScoreNet_eq_integral, ← integral_sub hReal hAt]
  change |∫ u in Ioc a b, diff u| ≤ (b - a) * C
  have hc : IntegrableOn (fun _ : ℝ => C) (Ioc a b) :=
    (continuous_const.integrableOn_Icc (a := a) (b := b)).mono_set Ioc_subset_Icc_self
  have hAbs : IntegrableOn (fun u => |diff u|) (Ioc a b) := by
    simpa only [IntegrableOn, Real.norm_eq_abs] using hi.norm
  calc
    _ ≤ ∫ u in Ioc a b, |diff u| := by
      simpa only [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (μ := volume.restrict (Ioc a b)) diff)
    _ ≤ ∫ _u in Ioc a b, C := setIntegral_mono_on hAbs hc measurableSet_Ioc point
    _ = _ := by simp [Measure.real, Real.volume_Ioc, sub_nonneg.mpr hab]

theorem painted_join_abs_sub_marker_join_le (places : PlaceChoices) (t : ℕ → ℝ)
    (ht : Monotone t) (h0 : 0 ≤ t 0) (m N : ℕ) (hN : Real.exp (t m) < (N : ℝ)) :
    |joinCost (range m) (fun j => paintedBlockNet (paintedPath (sexticStep places)) N
        (t j) (t (j+1))) -
      joinCost (range m) (fun j => leftScoreNet places N (t j) (t (j+1)))| ≤
      ∑ j ∈ range m, blockDriftBound (t j) (t (j+1)) := by
  apply joinCost_abs_sub_le_of_block_errors
  intro j hj
  exact painted_net_abs_sub_leftScore_le places (h0.trans (ht (Nat.zero_le j)))
    (ht j.le_succ) ((Real.exp_le_exp.mpr (ht (mem_range.mp hj))).trans_lt hN)

theorem smaller_volume_le_marker_join_add_drift (places : PlaceChoices) (t : ℕ → ℝ)
    (ht : Monotone t) (h0 : 0 ≤ t 0) (m N : ℕ) (hN : Real.exp (t m) < (N : ℝ)) :
    min (posBlock (t 0) (t m)) (negBlock (t 0) (t m)) ≤
      joinCost (range m) (fun j => leftScoreNet places N (t j) (t (j+1))) +
        2 * ∑ j ∈ range m, blockDriftBound (t j) (t (j+1)) := by
  have hLocal : (∑ j ∈ range m,
      min (posBlock (t j) (t (j+1))) (negBlock (t j) (t (j+1)))) ≤
      ∑ j ∈ range m, blockDriftBound (t j) (t (j+1)) :=
    sum_le_sum fun j _ => smaller_volume_le_single_gap places (h0.trans (ht (Nat.zero_le j)))
      (ht j.le_succ)
  rw [sextic_partition_min_eq places t ht h0 m N hN]
  linarith only [hLocal, (abs_le.mp (painted_join_abs_sub_marker_join_le places t ht h0 m N hN)).2]

private theorem blockDriftBound_le_of_sqrt_mesh {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b)
    (h : ((⌈Real.exp b⌉₊ - ⌈Real.exp a⌉₊ : ℕ) : ℝ) ≤ 2 * Real.exp (a/2)) :
    blockDriftBound a b ≤ 4*b*(b-a) := by
  have hExp : Real.exp (a/2) * Real.exp (-(1/2 : ℝ)*a) = 1 := by
    rw [← Real.exp_add, show a/2 + -(1/2 : ℝ)*a = 0 by ring, Real.exp_zero]
  unfold blockDriftBound
  calc
    _ ≤ (b-a) * (2 * Real.exp (a/2) * (2*b) * Real.exp (-(1/2 : ℝ)*a)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (by linarith))
          (Real.exp_pos _).le) (sub_nonneg.mpr hab)
    _ = (4*b*(b-a)) * (Real.exp (a/2) * Real.exp (-(1/2 : ℝ)*a)) := by ring
    _ = _ := by rw [hExp, mul_one]

theorem total_drift_le_of_sqrt_mesh (t : ℕ → ℝ) (ht : Monotone t) (h0 : 0 ≤ t 0)
    (m : ℕ) (h : ∀ j ∈ range m,
      ((⌈Real.exp (t (j+1))⌉₊ - ⌈Real.exp (t j)⌉₊ : ℕ) : ℝ) ≤ 2 * Real.exp (t j / 2)) :
    (∑ j ∈ range m, blockDriftBound (t j) (t (j+1))) ≤ 4 * t m * (t m - t 0) := by
  have hTel (k : ℕ) : (∑ j ∈ range k, (t (j+1) - t j)) = t k - t 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, ih]
      ring
  calc
    _ ≤ ∑ j ∈ range m, (4 * t m) * (t (j+1) - t j) := by
      apply sum_le_sum
      intro j hj
      have hOrder := ht j.le_succ
      exact (blockDriftBound_le_of_sqrt_mesh (h0.trans (ht (Nat.zero_le j))) hOrder (h j hj)).trans
        (mul_le_mul_of_nonneg_right (by linarith [ht (mem_range.mp hj)]) (sub_nonneg.mpr hOrder))
    _ = _ := by rw [← Finset.mul_sum, hTel]

/-- A sum at the cutoffs suffices. The cuts may include all the green
markers, and also the window endpoints or additional cuts. -/
theorem cofinal_volumes_of_marker_joins (places : PlaceChoices)
    (h : ∀ κ : ℝ, 0 < κ → κ < 1/2 → ∃ δ > 0, ∀ U₀ : ℝ, ∃ U ≥ U₀,
      ∃ (t : ℕ → ℝ) (m N : ℕ), Monotone t ∧ 0 ≤ t 0 ∧
        t 0 = U ∧ t m = (1+δ)*U ∧ Real.exp (t m) < (N : ℝ) ∧
        joinCost (range m) (fun j => leftScoreNet places N (t j) (t (j+1))) +
          2 * ∑ j ∈ range m, blockDriftBound (t j) (t (j+1)) ≤ Real.exp (κ*U)) :
    CofinalSexticVolumes := by
  intro κ hκ hκ'
  obtain ⟨δ, hδ, hCuts⟩ := h κ hκ hκ'
  refine ⟨δ, hδ, fun U₀ => ?_⟩
  obtain ⟨U, hU, t, m, N, ht, h0, hstart, hend, hN, hBudget⟩ := hCuts U₀
  have hV := (smaller_volume_le_marker_join_add_drift places t ht h0 m N hN).trans hBudget
  exact ⟨U, hU, by simpa only [hstart, hend, sexticSmallerDiskVolume, posBlock, negBlock] using hV⟩

end
end PrimeHorn

#print axioms PrimeHorn.joinCost_abs_sub_le_of_block_errors
#print axioms PrimeHorn.painted_net_abs_sub_leftScore_le
#print axioms PrimeHorn.painted_join_abs_sub_marker_join_le
#print axioms PrimeHorn.smaller_volume_le_marker_join_add_drift
#print axioms PrimeHorn.total_drift_le_of_sqrt_mesh
#print axioms PrimeHorn.cofinal_volumes_of_marker_joins
