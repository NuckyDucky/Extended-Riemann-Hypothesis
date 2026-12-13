import FixedDottieShells
import FixedDottieTwoTest

/-! # Convergent dyadic series for the true Taylor data

The error sequence is absolutely summable by the geometric estimate at two.
Its consecutive differences are the finite shell moments. Thus each jet
is reconstructed by summing the shells and subtracting one pole correction.
-/

namespace FieldTarget.FixedDottieMesh

open DiskMatrix Filter Finset
open scoped Topology

noncomputable section

variable (K : Type) [Field K] [NumberField K]

theorem dyadic_jet_error (a : Address) (k N : ℕ) :
    ‖jet (mixedThetaCompletedReading K) (point a) k - momentJet K (2^N) a k‖ ≤
      twoMass K * (outer a)⁻¹ ^ k * ((2 : ℝ)⁻¹)^N := by
  have hS : (1 : ℝ) ≤ 2^N := one_le_pow₀ (by norm_num)
  have hR := (size_pos a).trans (size_lt_outer a)
  refine (moment_jet_error K hS a k).trans ?_
  refine (mul_le_mul_of_nonneg_right (thetaTail_le_twoMass K hS)
    (pow_nonneg (inv_nonneg.mpr hR.le) k)).trans_eq ?_
  simp only [div_eq_mul_inv, inv_pow]
  exact mul_right_comm _ _ _

theorem dyadic_errors_summable (a : Address) (k : ℕ) :
    Summable (fun N : ℕ => ‖jet (mixedThetaCompletedReading K) (point a) k -
      momentJet K (2^N) a k‖) := by
  have h := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (dyadic_jet_error K a k)
    (h.mul_left (twoMass K * (outer a)⁻¹ ^ k))

theorem momentShell_summable_norm (a : Address) (k : ℕ) :
    Summable (fun j => ‖momentShell K a k j‖) := by
  let e := fun N : ℕ => jet (mixedThetaCompletedReading K) (point a) k - momentJet K (2^N) a k
  have he : Summable (fun N => ‖e N‖) := dyadic_errors_summable K a k
  have hnext : Summable (fun j => ‖e (j+1)‖) := (summable_nat_add_iff 1).mpr he
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_) (he.add hnext)
  have h : momentShell K a k j = e j - e (j+1) := by
    unfold e
    rw [momentShell_eq_sub, sub_sub_sub_cancel_left]
  rw [h]
  exact norm_sub_le _ _

theorem momentShell_hasSum (a : Address) (k : ℕ) :
    HasSum (momentShell K a k)
      (jet (mixedThetaCompletedReading K) (point a) k + poleCorrection K a k) := by
  let t := jet (mixedThetaCompletedReading K) (point a) k
  let e := fun N : ℕ => t - momentJet K (2^N) a k
  have he : Summable e := Summable.of_norm (dyadic_errors_summable K a k)
  have heq : (fun N => ∑ j ∈ range N, momentShell K a k j) =
      fun N => t + poleCorrection K a k - e N := by
    funext N
    unfold e
    rw [momentJet_eq_shells]
    abel
  rw [hasSum_iff_tendsto_nat_of_summable_norm (momentShell_summable_norm K a k), heq]
  simpa only [sub_zero] using
    (tendsto_const_nhds (x := t + poleCorrection K a k)).sub he.tendsto_atTop_zero

theorem twoScore_eq_shells {d : ℕ} (a : Address) (b : Fin d → ℚ × ℚ) (m N : ℕ) :
    twoScore K a b m N =
      score (fun k => ∑ j ∈ range N, momentShell K a k j - poleCorrection K a k)
        b (size a) (outer a) (twoCap K) m + twoCharge K a b N := by
  rw [twoScore, funext (fun k => momentJet_eq_shells K a k N)]

end
end FieldTarget.FixedDottieMesh

#print axioms FieldTarget.FixedDottieMesh.dyadic_jet_error
#print axioms FieldTarget.FixedDottieMesh.dyadic_errors_summable
#print axioms FieldTarget.FixedDottieMesh.momentShell_summable_norm
#print axioms FieldTarget.FixedDottieMesh.momentShell_hasSum
#print axioms FieldTarget.FixedDottieMesh.twoScore_eq_shells
