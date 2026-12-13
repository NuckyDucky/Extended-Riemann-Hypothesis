import FixedDottieJets
import DiskMatrixNoise

/-! # Certifying a matrix score using a finite Mellin cutoff

The charge for replacing the true jets by the truncated jets is uniform
in the number of measured rows. A strict score margin therefore persists
after charging the tail for every sufficiently large integral cutoff.
-/

namespace FieldTarget.FixedDottieMesh

open DiskMatrix Metric Finset Filter
open scoped Topology

noncomputable section

variable (K : Type) [Field K] [NumberField K] {d : ℕ}

theorem truncation_noise_le (S : ℝ) (a : Address) (b : Fin d → ℚ × ℚ) (m : ℕ) :
    noise b (fun i => thetaTail K S * (outer a)⁻¹ ^ i) (size a) m ≤
      cap b (size a) * (63 * thetaTail K S) := by
  have hR := (size_pos a).trans (size_lt_outer a)
  have hc : 0 ≤ cap b (size a) :=
    sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (pow_nonneg (size_pos a).le _)
  refine (noise_le_cap_mul b (size_pos a).le ?_).trans
    (mul_le_mul_of_nonneg_left (truncation_sum_le K S a m) hc)
  exact fun _ _ => mul_nonneg (thetaTail_nonneg K S) (pow_nonneg (inv_nonneg.mpr hR.le) _)

theorem truncation_score_error {S : ℝ} (hS : 1 ≤ S) (a : Address)
    (b : Fin d → ℚ × ℚ) (B : ℝ) (m : ℕ) :
    |score (jet (mixedThetaCompletedReading K) (point a)) b (size a) (outer a) B m -
      score (jet (mixedThetaCompletedTruncation K S) (point a)) b (size a) (outer a) B m| ≤
      cap b (size a) * (63 * thetaTail K S) := by
  rw [score, score, add_sub_add_right_eq_sub]
  exact (abs_residual_sub_le_noise b (size_pos a).le
    (fun i _ => truncation_jet_error K hS a i)).trans (truncation_noise_le K S a b m)

theorem truncation_score_eventually (a : Address) (b : Fin d → ℚ × ℚ) (B : ℝ)
    (m : ℕ) {T : ℝ}
    (h : score (jet (mixedThetaCompletedReading K) (point a)) b (size a) (outer a) B m < T) :
    ∀ᶠ S : ℕ in atTop, score (jet (mixedThetaCompletedTruncation K S) (point a))
      b (size a) (outer a) B m + cap b (size a) * (63 * thetaTail K S) < T := by
  have hlim : Tendsto (fun n : ℕ => cap b (size a) * (63 * thetaTail K n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      ((thetaTail_nat_tendsto K).const_mul (63 : ℝ)).const_mul (cap b (size a))
  have hgap := half_pos (sub_pos.mpr h)
  filter_upwards [eventually_ge_atTop (1 : ℕ), hlim.eventually (gt_mem_nhds hgap)] with S hS hε
  have herr := (abs_le.mp (truncation_score_error K
    (S := (S : ℝ)) (by exact_mod_cast hS) a b B m)).1
  linarith only [herr, hε]

theorem truncation_score_iff (a : Address) (b : Fin d → ℚ × ℚ) (B : ℝ) (m : ℕ) (T : ℝ) :
    score (jet (mixedThetaCompletedReading K) (point a)) b (size a) (outer a) B m < T ↔
    ∃ S : ℕ, 1 ≤ S ∧ score (jet (mixedThetaCompletedTruncation K S) (point a))
      b (size a) (outer a) B m + cap b (size a) * (63 * thetaTail K S) < T := by
  constructor
  · intro h
    exact ((eventually_ge_atTop (1 : ℕ)).and (truncation_score_eventually K a b B m h)).exists
  · rintro ⟨S, hS, hs⟩
    have herr := (abs_le.mp (truncation_score_error K
      (S := (S : ℝ)) (by exact_mod_cast hS) a b B m)).2
    linarith only [herr, hs]

end
end FieldTarget.FixedDottieMesh

#print axioms FieldTarget.FixedDottieMesh.truncation_noise_le
#print axioms FieldTarget.FixedDottieMesh.truncation_score_error
#print axioms FieldTarget.FixedDottieMesh.truncation_score_eventually
#print axioms FieldTarget.FixedDottieMesh.truncation_score_iff
