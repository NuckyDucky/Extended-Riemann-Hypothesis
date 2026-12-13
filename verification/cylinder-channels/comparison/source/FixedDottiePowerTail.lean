import FixedDottieCap
import FixedDottiePositive

/-! # Radial tail bounds from single positive Mellin values

At the integer p+1 the two weights are t^p and 1/t^(p+1). The first already
dominates S^p above S, while the second contributes a nonnegative amount.
-/

namespace FieldTarget.FixedDottieMesh

open Complex MeasureTheory Set Filter
open DedekindZetaZeroFree.AbelianQuotient
open DedekindZetaZeroFree.Hecke

noncomputable section

variable (K : Type) [Field K] [NumberField K]

private theorem integrand_integrable (w : ℂ) :
    IntegrableOn (mixedThetaIntegrand K w) (Ioi 1) := by
  let P := Theta.mixedThetaPair K
  have hk := Theta.mixedThetaPair_k K
  have ha := mellinSplitRemainder_f_integrable P hk w
  have hb := mellinSplitRemainder_g_integrable P hk w
  rw [show P.g = P.f from mixedThetaPair_global_selfDual K,
    show P.g₀ = P.f₀ from mixedThetaPair_global_g₀_eq_f₀ K] at hb
  convert ha.add hb using 1
  funext x
  simp only [mixedThetaIntegrand, add_mul, Pi.add_apply, P]

theorem integrand_nat_re (p : ℕ) {t : ℝ} (ht : 0 < t) :
    (mixedThetaIntegrand K (p + 1) t).re =
    (t ^ p + (t ^ (p+1))⁻¹) * ‖(Theta.mixedThetaPair K).f t - (Theta.mixedThetaPair K).f₀‖ := by
  rw [mixedThetaIntegrand, add_sub_cancel_right, cpow_natCast, cpow_neg,
    ← Nat.cast_add_one, cpow_natCast]
  conv_lhs => rw [theta_remainder_eq_norm K ht]
  rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_inv, ← Complex.ofReal_add,
    ← Complex.ofReal_mul, Complex.ofReal_re]

theorem thetaTail_power_le (p : ℕ) {S : ℝ} (hS : 1 ≤ S) :
    S ^ p * thetaTail K S ≤ 2 * ((Theta.mixedThetaPair K).Λ₀ (p+1)).re := by
  let q (t : ℝ) := ‖(Theta.mixedThetaPair K).f t - (Theta.mixedThetaPair K).f₀‖
  let g (t : ℝ) := (mixedThetaIntegrand K (p+1) t).re
  have hq : IntegrableOn q (Ioi S) := by
    have h : IntegrableOn (fun t : ℝ => (Theta.mixedThetaPair K).f t -
        (Theta.mixedThetaPair K).f₀) (Ioi 1) := by
      simpa only [sub_self, cpow_zero, one_mul] using
        mellinSplitRemainder_f_integrable (Theta.mixedThetaPair K) (Theta.mixedThetaPair_k K) 1
    exact (h.mono_set (Ioi_subset_Ioi hS)).norm
  have hI := integrand_integrable K (p+1)
  have hg : IntegrableOn g (Ioi 1) := hI.re
  have hpos (t : ℝ) (ht : t ∈ Ioi (1 : ℝ)) : 0 ≤ g t := by
    have ht₀ : 0 < t := zero_lt_one.trans ht
    unfold g
    rw [integrand_nat_re K p ht₀]
    positivity
  have hmain : (∫ t in Ioi S, S ^ p * q t) ≤ ∫ t in Ioi S, g t := by
    apply setIntegral_mono_on (hq.const_mul _) (hg.mono_set (Ioi_subset_Ioi hS)) measurableSet_Ioi
    intro t ht
    have ht₀ : 0 < t := (zero_lt_one.trans_le hS).trans ht
    unfold g
    rw [integrand_nat_re K p ht₀]
    exact mul_le_mul_of_nonneg_right
      ((pow_le_pow_left₀ (zero_le_one.trans hS) ht.le p).trans
        (le_add_of_nonneg_right (by positivity))) (norm_nonneg _)
  have hsub : (∫ t in Ioi S, g t) ≤ ∫ t in Ioi 1, g t :=
    setIntegral_mono_set hg ((ae_restrict_mem measurableSet_Ioi).mono hpos)
      (Filter.Eventually.of_forall (fun _ hx => Ioi_subset_Ioi hS hx))
  have he : (∫ t in Ioi 1, g t) = ((Theta.mixedThetaPair K).Λ₀ (p+1)).re := by
    rw [mixedTheta_mellin_eq_integral]
    exact integral_re hI
  rw [integral_const_mul] at hmain
  change S ^ p * (2 * ∫ t in Ioi S, q t) ≤ _
  rw [mul_left_comm, ← he]
  exact mul_le_mul_of_nonneg_left (hmain.trans hsub) (by norm_num)

theorem thetaTail_le_two {S : ℝ} (hS : 1 ≤ S) :
    thetaTail K S ≤ 2 * ((Theta.mixedThetaPair K).Λ₀ 2).re / S := by
  apply (le_div_iff₀ (zero_lt_one.trans_le hS)).mpr
  rw [mul_comm]
  simpa only [pow_one, Nat.cast_one, one_add_one_eq_two] using thetaTail_power_le K 1 hS

end
end FieldTarget.FixedDottieMesh

#print axioms FieldTarget.FixedDottieMesh.integrand_nat_re
#print axioms FieldTarget.FixedDottieMesh.thetaTail_power_le
#print axioms FieldTarget.FixedDottieMesh.thetaTail_le_two
