import FixedDottieTwo
import DiskMatrixComplete

/-! # Matrix tests with dyadic moments and one right-hand field value

The rational inverse is chosen once on the disk. Both the number of rows m
and the cutoff exponent N can thereafter grow independently. In particular
the diagonal m = N suffices for a single finite witness.
-/

namespace FieldTarget.FixedDottieMesh

open DiskMatrix Metric Finset Filter
open scoped Topology

noncomputable section

variable (K : Type) [Field K] [NumberField K] {d : ℕ}

def twoCharge (a : Address) (b : Fin d → ℚ × ℚ) (N : ℕ) : ℝ :=
  cap b (size a) * (63 * (twoMass K / 2 ^ N))

def twoScore (a : Address) (b : Fin d → ℚ × ℚ) (m N : ℕ) : ℝ :=
  score (momentJet K (2 ^ N) a) b (size a) (outer a) (twoCap K) m + twoCharge K a b N

theorem twoCharge_tendsto (a : Address) (b : Fin d → ℚ × ℚ) :
    Tendsto (twoCharge K a b) atTop (𝓝 0) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
  unfold twoCharge
  simpa only [div_eq_mul_inv, inv_pow, mul_zero] using
    ((h.const_mul (twoMass K)).const_mul (63 : ℝ)).const_mul (cap b (size a))

theorem two_score_error (a : Address) (b : Fin d → ℚ × ℚ) (m N : ℕ) :
    |score (jet (mixedThetaCompletedReading K) (point a)) b (size a) (outer a) (twoCap K) m -
      score (momentJet K (2^N) a) b (size a) (outer a) (twoCap K) m| ≤ twoCharge K a b N := by
  have hS : (1 : ℝ) ≤ 2^N := one_le_pow₀ (by norm_num)
  have hc : 0 ≤ cap b (size a) :=
    sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (pow_nonneg (size_pos a).le _)
  rw [← funext (truncation_jet_eq_moment K hS a)]
  exact (truncation_score_error K hS a b (twoCap K) m).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (thetaTail_le_twoMass K hS) (by norm_num)) hc)

theorem two_no_zero (a : Address) (b : Fin d → ℚ × ℚ) {m N : ℕ}
    (h : twoScore K a b m N < 1) :
    ∀ z ∈ closedBall (point a) (size a), mixedThetaCompletedReading K z ≠ 0 := by
  have herr := (abs_le.mp (two_score_error K a b m N)).2
  apply no_zero (outer_diff K a) (fun z hz => outer_bound_two K a z (sphere_subset_closedBall hz))
    (size_lt_outer a) (b := b) (m := m)
  unfold twoScore at h
  linarith only [h, herr]

/-- Once a disk is clear, the same rational column works for every pair of
sufficiently large row counts and cutoff exponents. -/
theorem eventually_two_moments (a : Address)
    (h : ∀ z ∈ closedBall (point a) (size a), mixedThetaCompletedReading K z ≠ 0) :
    ∃ (d : ℕ) (b : Fin d → ℚ × ℚ) (L : ℕ), ∀ m ≥ L, ∀ N ≥ L,
      d ≤ m ∧ twoScore K a b m N < 1 := by
  obtain ⟨d, b, hb⟩ := eventually_small (size_pos a).le (size_lt_outer a) (outer_diff K a)
    h (twoCap K) (by norm_num : (0 : ℝ) < 1/2)
  obtain ⟨M, hM⟩ := eventually_atTop.mp hb
  obtain ⟨R, hR⟩ := eventually_atTop.mp ((twoCharge_tendsto K a b).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/4)))
  refine ⟨d, b, max M R, fun m hm N hN => ?_⟩
  obtain ⟨hd, hscore⟩ := hM m ((le_max_left _ _).trans hm)
  have hcharge := hR N ((le_max_right _ _).trans hN)
  have herr := (abs_le.mp (two_score_error K a b m N)).1
  refine ⟨hd, ?_⟩
  unfold twoScore
  linarith only [hscore, hcharge, herr]

theorem nonzero_iff_two_moments (a : Address) :
    (∀ z ∈ closedBall (point a) (size a), mixedThetaCompletedReading K z ≠ 0) ↔
      ∃ (d : ℕ) (b : Fin d → ℚ × ℚ) (m : ℕ), d ≤ m ∧ twoScore K a b m m < 1 := by
  constructor
  · intro h
    obtain ⟨d, b, L, hL⟩ := eventually_two_moments K a h
    exact ⟨d, b, L, hL L le_rfl L le_rfl⟩
  · rintro ⟨_, b, _, _, hs⟩
    exact two_no_zero K a b hs

end
end FieldTarget.FixedDottieMesh

#print axioms FieldTarget.FixedDottieMesh.twoCharge_tendsto
#print axioms FieldTarget.FixedDottieMesh.two_score_error
#print axioms FieldTarget.FixedDottieMesh.two_no_zero
#print axioms FieldTarget.FixedDottieMesh.eventually_two_moments
#print axioms FieldTarget.FixedDottieMesh.nonzero_iff_two_moments
