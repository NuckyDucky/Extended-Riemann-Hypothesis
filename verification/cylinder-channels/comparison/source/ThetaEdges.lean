import ThetaStrip
import GammaEdges
import FieldGrowth

namespace FieldTarget.PrimePairs.ThetaEdges

open Complex NumberField
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Arith Artin.Dedekind
open DedekindZetaZeroFree.AbelianQuotient

variable {K : Type} [Field K] [NumberField K] {g : ℂ → ℂ}

private theorem zeta_bound (K : Type) [Field K] [NumberField K] :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℂ, 3 / 2 ≤ z.re → ‖dedekindZeta K z‖ ≤ M := by
  have hm := (weight_sum K (s := 3 / 2) (by norm_num)).summable.norm
  refine ⟨∑' I : Ideal (𝓞 K), ‖weight K (3 / 2) I‖,
    tsum_nonneg (fun _ => norm_nonneg _), fun z hz => ?_⟩
  have hs := weight_sum K (s := z) (by linarith)
  rw [← hs.tsum_eq]
  apply (norm_tsum_le_tsum_norm hs.summable.norm).trans
  refine hs.summable.norm.tsum_le_tsum (fun I => ?_) hm
  by_cases h : I.absNorm = 0
  · have hn : -z ≠ 0 := neg_ne_zero.mpr (by rintro rfl; norm_num at hz)
    rw [weight, h, Nat.cast_zero, zero_cpow hn, norm_zero]
    exact norm_nonneg _
  have hp := Nat.pos_of_ne_zero h
  rw [weight, weight, norm_natCast_cpow_of_pos hp, norm_natCast_cpow_of_pos hp, neg_re,
    neg_re, div_ofNat_re, re_ofNat]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.succ_le_of_lt hp)
    (neg_le_neg hz)

theorem right (hg : IsContinuation K g) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ z : ℂ, 3 / 2 ≤ z.re → ‖g z‖ ≤ A * ‖z + 2‖ := by
  obtain ⟨M, hM, hζ⟩ := zeta_bound K
  refine ⟨M, hM, fun z hz => ?_⟩
  have hn : ‖z - 1‖ ≤ ‖z + 2‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq,
      ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
    norm_num
    nlinarith
  rw [hg.eqOn z (by linarith), norm_mul, mul_comm]
  exact mul_le_mul (hζ z hz) hn (norm_nonneg _) hM

theorem left (hg : IsContinuation K g) :
    ∃ (A : ℝ) (d : ℕ), 0 ≤ A ∧ ∀ z : ℂ, z.re = -1 / 2 →
      ‖g z‖ ≤ A * ‖z + 2‖ ^ d := by
  obtain ⟨A, hA, d, hratio⟩ := gamma_ratio_left_edge K
  obtain ⟨M, hM, hζ⟩ := zeta_bound K
  refine ⟨A * M, d + 1, by positivity, fun z hz => ?_⟩
  have h0 : z ≠ 0 := by rintro rfl; norm_num at hz
  have h1 : z ≠ 1 := by rintro rfl; norm_num at hz
  have hr : 3 / 2 ≤ (1 - z).re := by norm_num [hz]
  have hr' : 1 < (1 - z).re := by linarith
  let P := Theta.mixedThetaPair K
  have hk : P.k = 1 := Theta.mixedThetaPair_k K
  have he : P.Λ z = P.Λ (1 - z) :=
    DedekindZetaZeroFree.Hecke.weakFEPair_selfDual_reflection P hk
      (DedekindZetaZeroFree.Hecke.mixedThetaPair_global_selfDual K)
      (DedekindZetaZeroFree.Hecke.mixedThetaPair_global_g₀_eq_f₀ K)
      (DedekindZetaZeroFree.Hecke.mixedThetaPair_global_ε_eq_one K) z h0 h1
  have hm : P.Λ (1 - z) = dedekindGammaFactor K (1 - z) * dedekindZeta K (1 - z) :=
    (P.hasMellin (s := 1 - z) (by rwa [hk])).2.symm.trans
      (Theta.hasMellin_mixedThetaPair K hr').2
  have hu : meromorphicZeta g z = zetaGammaReciprocal K z * P.Λ z :=
    ThetaStrip.uncomplete hg h0 h1
  rw [he, hm, ← mul_assoc] at hu
  have hn : ‖z - 1‖ = ‖z + 2‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq,
      ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
    norm_num [hz]
  have hg' : g z = meromorphicZeta g z * (z - 1) := by
    rw [meromorphicZeta, div_mul_cancel₀ _ (sub_ne_zero.mpr h1)]
  rw [hg', hu, norm_mul, norm_mul, hn, pow_succ]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul (hratio z hz) (hζ _ hr)
    (norm_nonneg _) (by positivity)) (norm_nonneg _)).trans_eq (by ring)

end FieldTarget.PrimePairs.ThetaEdges

#print axioms FieldTarget.PrimePairs.ThetaEdges.right
#print axioms FieldTarget.PrimePairs.ThetaEdges.left

