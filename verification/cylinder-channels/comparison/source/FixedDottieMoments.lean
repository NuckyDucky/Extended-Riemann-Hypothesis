import FixedDottieJetNoise
import Mathlib.Analysis.Calculus.Deriv.ZPow

/-! # Matrix columns from finite logarithmic Mellin moments

Use partial fractions only in a neighborhood avoiding both poles.
The exact pole correction survives at every order, including order zero.
-/

namespace FieldTarget.FixedDottieMesh

open DiskMatrix Metric Filter MeasureTheory
open DedekindZetaZeroFree.AbelianQuotient
open scoped Interval Topology

noncomputable section

private theorem pole_jet (A c : ℂ) (hc₀ : c ≠ 0) (hc₁ : c ≠ 1) (k : ℕ) :
    jet (fun z : ℂ => A / (z * (1 - z))) c k =
      A * ((-1)^k / c^(k+1) + 1 / (1-c)^(k+1)) := by
  have he : (fun z : ℂ => A / (z * (1 - z))) =ᶠ[𝓝 c]
      fun z => A * (z⁻¹ + (1-z)⁻¹) := by
    filter_upwards [eventually_ne_nhds hc₀, eventually_ne_nhds hc₁] with z hz₀ hz₁
    have hz := sub_ne_zero.mpr hz₁.symm
    field_simp
    ring
  have h₀ : ContDiffAt ℂ (k : ℕ) (Inv.inv : ℂ → ℂ) c := contDiffAt_inv ℂ hc₀
  have h₁ : ContDiffAt ℂ (k : ℕ) (fun z : ℂ => (1-z)⁻¹) c :=
    (contDiffAt_const.sub contDiffAt_id).inv (sub_ne_zero.mpr hc₁.symm)
  have hi (w : ℂ) : iteratedDeriv k Inv.inv w =
      (-1 : ℂ) ^ k * k.factorial * (w^(k+1))⁻¹ := by
    rw [iteratedDeriv_eq_iterate, iter_deriv_inv, show (-1 - (k:ℤ)) = -((k+1:ℕ):ℤ) by omega,
      zpow_neg, zpow_natCast]
  have hs : (-1 : ℂ)^k * (-1)^k = 1 := by rw [← mul_pow]; norm_num
  rw [DiskMatrix.jet, he.iteratedDeriv_eq k,
    iteratedDeriv_const_mul_field A (fun z : ℂ => z⁻¹ + (1-z)⁻¹),
    iteratedDeriv_fun_add h₀ h₁, iteratedDeriv_comp_const_sub k (Inv.inv : ℂ → ℂ) 1]
  simp only [hi, smul_eq_mul]
  rw [div_eq_iff (show (k.factorial : ℂ) ≠ 0 by exact_mod_cast Nat.factorial_ne_zero k)]
  rw [← mul_assoc ((-1 : ℂ)^k) _ ((1-c)^(k+1))⁻¹, ← mul_assoc ((-1 : ℂ)^k) _ (k.factorial : ℂ),
    hs, div_eq_mul_inv, one_div]
  ring

variable (K : Type) [Field K] [NumberField K]

/-- The coefficient of order k, expressed using one finite logarithmic moment. -/
def momentJet (S : ℝ) (a : Address) (k : ℕ) : ℂ :=
  (∫ x in (1 : ℝ)..S, foldedMellinLogWeight k (point a) x *
    ((Theta.mixedThetaPair K).f x - (Theta.mixedThetaPair K).f₀)) / k.factorial -
    (Theta.mixedThetaPair K).f₀ * ((-1)^k / (point a)^(k+1) + 1 / (1 - point a)^(k+1))

theorem truncation_jet_eq_moment {S : ℝ} (hS : 1 ≤ S) (a : Address) (k : ℕ) :
    jet (mixedThetaCompletedTruncation K S) (point a) k = momentJet K S a k := by
  have hR := (size_pos a).trans (size_lt_outer a)
  obtain ⟨hl, hu⟩ := outer_strip a (mem_closedBall_self hR.le)
  have hc₀ : point a ≠ 0 := by intro h; rw [h] at hl; norm_num at hl
  have hc₁ : point a ≠ 1 := by intro h; rw [h] at hu; norm_num at hu
  let A := (Theta.mixedThetaPair K).f₀
  let P := fun z : ℂ => A / (z * (1-z))
  have hp : ContDiffAt ℂ (k : ℕ) P (point a) :=
    contDiffAt_const.div (contDiffAt_id.mul (contDiffAt_const.sub contDiffAt_id))
      (mul_ne_zero hc₀ (sub_ne_zero.mpr hc₁.symm))
  have hf := (truncation_diff K hS).analyticAt (point a)
  change jet (mixedThetaTruncation K S - P) (point a) k = _
  rw [DiskMatrix.jet, iteratedDeriv_sub hf.contDiffAt hp, sub_div, truncation_moment K hS,
    ← DiskMatrix.jet, momentJet]
  exact congrArg (fun z => _ - z) (pole_jet A (point a) hc₀ hc₁ k)

theorem moment_jet_error {S : ℝ} (hS : 1 ≤ S) (a : Address) (k : ℕ) :
    ‖jet (mixedThetaCompletedReading K) (point a) k - momentJet K S a k‖ ≤
      thetaTail K S * (outer a)⁻¹ ^ k := by
  rw [← truncation_jet_eq_moment K hS]
  exact truncation_jet_error K hS a k

theorem moment_score_iff {d : ℕ} (a : Address) (b : Fin d → ℚ × ℚ) (B : ℝ) (m : ℕ) (T : ℝ) :
    score (jet (mixedThetaCompletedReading K) (point a)) b (size a) (outer a) B m < T ↔
    ∃ S : ℕ, 1 ≤ S ∧ score (momentJet K S a) b (size a) (outer a) B m +
      cap b (size a) * (63 * thetaTail K S) < T := by
  rw [truncation_score_iff K]
  refine exists_congr fun S => and_congr_right fun hS => ?_
  rw [funext (truncation_jet_eq_moment K (S := (S : ℝ)) (by exact_mod_cast hS) a)]

end
end FieldTarget.FixedDottieMesh

#print axioms FieldTarget.FixedDottieMesh.truncation_jet_eq_moment
#print axioms FieldTarget.FixedDottieMesh.moment_jet_error
#print axioms FieldTarget.FixedDottieMesh.moment_score_iff
