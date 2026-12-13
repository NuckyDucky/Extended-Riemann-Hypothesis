import FixedDottieOuter
import ComplexMellinFoldEstimates

/-! # The finite folded Mellin integral on the enlarged disks

The finite integral is entire. The subtraction of the exact pole term
preserves holomorphy on the outer disk, so the radial theta tail controls
a holomorphic difference there.
-/

namespace FieldTarget.FixedDottieMesh

open Complex Filter MeasureTheory Metric Set
open DedekindZetaZeroFree.AbelianQuotient
open scoped Interval Topology

noncomputable section

variable (K : Type) [Field K] [NumberField K]

def thetaTail (S : ℝ) : ℝ :=
  2 * (∫ t : ℝ in Ioi S, ‖(Theta.mixedThetaPair K).f t - (Theta.mixedThetaPair K).f₀‖)

theorem thetaTail_nonneg (S : ℝ) : 0 ≤ thetaTail K S := by
  exact mul_nonneg (by norm_num) (integral_nonneg fun _ => norm_nonneg _)

theorem thetaTail_tendsto : Tendsto (thetaTail K) atTop (𝓝 0) := by
  have h := tendsto_integral_Ioi_zero
    (f := fun t : ℝ => ‖(Theta.mixedThetaPair K).f t - (Theta.mixedThetaPair K).f₀‖)
    (μ := volume) (tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop)
  unfold thetaTail
  simpa only [id_eq, mul_zero] using h.const_mul (2 : ℝ)

theorem thetaTail_nat_tendsto : Tendsto (fun n : ℕ => thetaTail K n) atTop (𝓝 0) :=
  (thetaTail_tendsto K).comp tendsto_natCast_atTop_atTop

private def radial (t : ℝ) : ℂ := (Theta.mixedThetaPair K).f t - (Theta.mixedThetaPair K).f₀

private theorem radial_integrable {S : ℝ} (hS : 1 ≤ S) :
    IntervalIntegrable (radial K) volume 1 S := by
  have hi : IntegrableOn (radial K) (Ioi 1) := by
    unfold radial
    simpa only [sub_self, cpow_zero, one_mul] using
      DedekindZetaZeroFree.Hecke.mellinSplitRemainder_f_integrable
        (Theta.mixedThetaPair K) (Theta.mixedThetaPair_k K) 1
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hS).mpr
    (hi.mono_set (fun _ hx => hx.1))

private theorem truncation_folded {S : ℝ} (hS : 1 ≤ S) :
    mixedThetaTruncation K S = foldedMellinTruncation (radial K) S := by
  funext w
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le hS] at hx
  change _ = foldedMellinWeight w x * _
  rw [foldedMellinWeight_eq_cpow w (zero_lt_one.trans_le hx.1)]
  rfl

theorem truncation_diff {S : ℝ} (hS : 1 ≤ S) :
    Differentiable ℂ (mixedThetaTruncation K S) := by
  rw [truncation_folded K hS]
  exact foldedMellinTruncation_differentiable hS (radial_integrable K hS)

/-- Each derivative of the finite part is a finite log moment. -/
theorem truncation_moment {S : ℝ} (hS : 1 ≤ S) (k : ℕ) (w : ℂ) :
    iteratedDeriv k (mixedThetaTruncation K S) w =
      ∫ x in (1 : ℝ)..S, foldedMellinLogWeight k w x *
        ((Theta.mixedThetaPair K).f x - (Theta.mixedThetaPair K).f₀) := by
  rw [truncation_folded K hS]
  exact foldedMellinTruncation_iteratedDeriv_eq_integral hS (radial_integrable K hS) k w

theorem truncation_outer_diff {S : ℝ} (hS : 1 ≤ S) (a : Address) :
    DifferentiableOn ℂ (mixedThetaCompletedTruncation K S) (closedBall (point a) (outer a)) := by
  have hden : Differentiable ℂ (fun w : ℂ => w * (1 - w)) :=
    differentiable_id.mul ((differentiable_const (1 : ℂ)).sub differentiable_id)
  apply (truncation_diff K hS).differentiableOn.sub
  refine (differentiable_const (Theta.mixedThetaPair K).f₀).differentiableOn.div
    hden.differentiableOn ?_
  intro z hz
  obtain ⟨hl, hu⟩ := outer_strip a hz
  have hz₀ : z ≠ 0 := by rintro rfl; norm_num at hl
  have hz₁ : z ≠ 1 := by rintro rfl; norm_num at hu
  exact mul_ne_zero hz₀ (sub_ne_zero.mpr hz₁.symm)

theorem truncation_outer_error {S : ℝ} (hS : 1 ≤ S) (a : Address) :
    ∀ z ∈ closedBall (point a) (outer a),
      ‖mixedThetaCompletedReading K z - mixedThetaCompletedTruncation K S z‖ ≤ thetaTail K S := by
  intro z hz
  obtain ⟨hl, hu⟩ := outer_strip a hz
  exact mixedThetaCompletedTruncation_error_le K S hS z
    (by linarith only [hl]) (by linarith only [hu])

end
end FieldTarget.FixedDottieMesh

#print axioms FieldTarget.FixedDottieMesh.thetaTail_nonneg
#print axioms FieldTarget.FixedDottieMesh.thetaTail_tendsto
#print axioms FieldTarget.FixedDottieMesh.thetaTail_nat_tendsto
#print axioms FieldTarget.FixedDottieMesh.truncation_diff
#print axioms FieldTarget.FixedDottieMesh.truncation_moment
#print axioms FieldTarget.FixedDottieMesh.truncation_outer_diff
#print axioms FieldTarget.FixedDottieMesh.truncation_outer_error
