import FixedDottieTruncation
import DiskMatrixJet

/-! # Coefficient error from the finite mixed-theta cutoff

Apply the Cauchy estimate once to the difference of the two readings.
Scaling the resulting coefficient error by the inner radius produces a
geometric series whose total is at most 63 times the radial tail.
-/

namespace FieldTarget.FixedDottieMesh

open DiskMatrix Metric Finset

noncomputable section

variable (K : Type) [Field K] [NumberField K]

theorem truncation_jet_error {S : ℝ} (hS : 1 ≤ S) (a : Address) (k : ℕ) :
    ‖jet (mixedThetaCompletedReading K) (point a) k -
      jet (mixedThetaCompletedTruncation K S) (point a) k‖ ≤
      thetaTail K S * (outer a)⁻¹ ^ k := by
  have hR := (size_pos a).trans (size_lt_outer a)
  have hF := outer_diff K a
  have hG := truncation_outer_diff K hS a
  have hD := hF.sub hG
  have h := norm_contourTaylorCoeff_le hR hD.continuousOn
    (fun z hz => truncation_outer_error K hS a z (sphere_subset_closedBall hz)) k
  have hf := hF.analyticAt (closedBall_mem_nhds (point a) hR)
  have hg := hG.analyticAt (closedBall_mem_nhds (point a) hR)
  rw [contour_jet hR hD, DiskMatrix.jet, iteratedDeriv_sub hf.contDiffAt hg.contDiffAt, sub_div] at h
  exact h

theorem truncation_sum_le (S : ℝ) (a : Address) (m : ℕ) :
    ∑ i ∈ range m, thetaTail K S * (outer a)⁻¹ ^ i * size a ^ i ≤ 63 * thetaTail K S := by
  have hgeom := hasSum_geometric_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 62 / 63) (by norm_num)
  calc
    _ = thetaTail K S * ∑ i ∈ range m, (62 / 63 : ℝ) ^ i := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [← ratio a, div_eq_mul_inv, mul_pow]
      ring
    _ ≤ thetaTail K S * (1 - 62 / 63)⁻¹ :=
      mul_le_mul_of_nonneg_left
        ((hgeom.summable.sum_le_tsum (range m) (fun i _ => pow_nonneg (by norm_num) i)).trans_eq
          hgeom.tsum_eq) (thetaTail_nonneg K S)
    _ = _ := by ring

theorem truncation_jet_mass_le {S : ℝ} (hS : 1 ≤ S) (a : Address) (m : ℕ) :
    ∑ i ∈ range m, ‖jet (mixedThetaCompletedReading K) (point a) i -
      jet (mixedThetaCompletedTruncation K S) (point a) i‖ * size a ^ i ≤
        63 * thetaTail K S := by
  refine le_trans (sum_le_sum fun i _ => ?_) (truncation_sum_le K S a m)
  exact mul_le_mul_of_nonneg_right (truncation_jet_error K hS a i) (pow_nonneg (size_pos a).le _)

end
end FieldTarget.FixedDottieMesh

#print axioms FieldTarget.FixedDottieMesh.truncation_jet_error
#print axioms FieldTarget.FixedDottieMesh.truncation_sum_le
#print axioms FieldTarget.FixedDottieMesh.truncation_jet_mass_le
