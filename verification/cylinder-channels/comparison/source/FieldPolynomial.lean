import ThetaEdges
import VerticalTransfer

namespace FieldTarget.PrimePairs.FieldPolynomial
open Complex MeasureTheory Set
open DedekindZetaZeroFree.AbelianQuotient
open OAI.NumberTheory.ExtendedRiemannHypothesis

variable (K : Type) [Field K] [NumberField K]

/-- Both folded Mellin powers are bounded by t on the expanded strip.
One convergent real moment controls every height. -/
theorem bounded_regular :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ z : ℂ, -1 / 2 ≤ z.re → z.re ≤ 3 / 2 →
      ‖(Theta.mixedThetaPair K).Λ₀ z‖ ≤ A := by
  let P := Theta.mixedThetaPair K
  let q := fun t : ℝ => ‖(t : ℂ) ^ ((2 : ℂ) - 1) * (P.f t - P.f₀)‖
  have hq : IntegrableOn q (Ioi 1) :=
    (DedekindZetaZeroFree.Hecke.mellinSplitRemainder_f_integrable
      P (Theta.mixedThetaPair_k K) 2).norm
  refine ⟨∫ t in Ioi (1 : ℝ), 2 * q t,
    integral_nonneg (fun t => mul_nonneg (by norm_num) (norm_nonneg _)), fun z ha hb => ?_⟩
  rw [mixedTheta_mellin_eq_integral]
  apply norm_integral_le_of_norm_le (hq.const_mul 2)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht1 : 1 ≤ t := le_of_lt ht
  have ht0 : 0 < t := zero_lt_one.trans_le ht1
  change ‖((t : ℂ) ^ (z - 1) + (t : ℂ) ^ (-z)) * (P.f t - P.f₀)‖ ≤ 2 * q t
  dsimp only [q]
  rw [norm_mul, norm_mul, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans ?_) (norm_nonneg _)
  simp only [norm_cpow_eq_rpow_re_of_pos ht0, sub_re, one_re, neg_re, re_ofNat]
  rw [two_mul]
  exact add_le_add (Real.rpow_le_rpow_of_exponent_le ht1 (by linarith))
    (Real.rpow_le_rpow_of_exponent_le ht1 (by linarith))

/-- Away from both poles the two elementary fractions each cost at most the
norm of the constant term. -/
theorem bounded_completed :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ z : ℂ, -1 / 2 ≤ z.re → z.re ≤ 3 / 2 →
      2 ≤ |z.im| → ‖(Theta.mixedThetaPair K).Λ z‖ ≤ A := by
  let P := Theta.mixedThetaPair K
  obtain ⟨A, hA, H⟩ := bounded_regular K
  refine ⟨A + ‖P.f₀‖ + ‖P.g₀‖, by positivity, fun z ha hb ht => ?_⟩
  have h0 : 1 ≤ ‖z‖ := by linarith [abs_im_le_norm z]
  have h1 : 1 ≤ ‖1 - z‖ := by
    have h := abs_im_le_norm (1 - z)
    rw [sub_im, one_im, zero_sub, abs_neg] at h
    linarith
  have hq {w c : ℂ} (hw : 1 ≤ ‖w‖) : ‖(1 / w) • c‖ ≤ ‖c‖ := by
    rw [norm_smul, norm_div, norm_one]
    exact mul_le_of_le_one_left (norm_nonneg _) (div_le_one_of_le₀ hw (norm_nonneg _))
  change ‖P.Λ z‖ ≤ _
  rw [WeakFEPair.Λ, show P.k = 1 from Theta.mixedThetaPair_k K, ofReal_one,
    show P.ε = 1 from DedekindZetaZeroFree.Hecke.mixedThetaPair_global_ε_eq_one K]
  exact (norm_sub_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add (H z ha hb) (hq h0))) (hq h1))

variable {K} {g : ℂ → ℂ}

/-- Polynomial vertical growth of the pole-removed function. No zero
hypothesis is used. -/
theorem growth (hg : IsContinuation K g) :
    ∃ (A : ℝ) (n : ℕ), 0 < A ∧ ∀ z : ℂ, 1/2 < z.re → z.re < 7/2 →
      ‖g z‖ ≤ A * (1 + ‖z‖)^n := by
  apply polynomial_of_edges hg.entire (ThetaEdges.left hg) (ThetaEdges.right hg)
  obtain ⟨C,hC,H⟩ := bounded_completed K
  obtain ⟨A,hA,B,hB,F⟩ := gamma_reciprocal_strip K
  refine ⟨A * C, B, by positivity, hB, fun z ha hb ht => ?_⟩
  have h0 : z ≠ 0 := by rintro rfl; norm_num at ht
  have h1 : z ≠ 1 := by rintro rfl; norm_num at ht
  have hden : ‖z - 1‖ ≤ ‖z + 2‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq,
      ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
    norm_num
    nlinarith
  have he : g z = meromorphicZeta g z * (z - 1) := by
    rw [meromorphicZeta, div_mul_cancel₀ _ (sub_ne_zero.mpr h1)]
  rw [he, ThetaStrip.uncomplete hg h0 h1, norm_mul, norm_mul]
  apply mul_le_mul _ hden (norm_nonneg _) (by positivity)
  exact (mul_le_mul (F z ha hb ht) (H z ha hb ht) (norm_nonneg _) (by positivity)).trans_eq
    (by ring)

end FieldTarget.PrimePairs.FieldPolynomial
#print axioms FieldTarget.PrimePairs.FieldPolynomial.bounded_regular
#print axioms FieldTarget.PrimePairs.FieldPolynomial.bounded_completed
#print axioms FieldTarget.PrimePairs.FieldPolynomial.growth
