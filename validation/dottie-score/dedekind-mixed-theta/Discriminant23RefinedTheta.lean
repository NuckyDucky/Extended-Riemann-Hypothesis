import Discriminant23RefinedHeat
import Discriminant23GaussTheta

namespace FieldTarget

open Complex Finset

noncomputable section

set_option exponentiation.threshold 1024

private def refinedPrincipalCoefficients : Array ℕ := #[
  0, 2, 0, 0, 2, 0, 4, 0, 4, 2, 0, 0, 4, 0, 0, 0,
  2, 0, 4, 0, 0, 0, 0, 2, 4, 2, 4, 4, 0, 0, 0, 0,
  4, 0, 0, 0, 6, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0,
  8, 2, 0, 0, 4, 0, 4, 0, 0, 0, 4, 4, 0, 0, 4, 0,
  6, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 4, 0,
  0, 2, 4, 0, 0, 0, 0, 4, 0, 0, 0, 0, 2, 4, 4, 0,
  8, 0, 0, 0, 2, 4, 0, 0, 4, 0, 0, 0, 8, 0, 0, 0,
  0, 0, 0, 0, 4, 4, 0, 0, 0, 2, 0, 4, 4, 0, 0, 0,
  4
]

private def refinedOtherCoefficients : Array ℕ := #[
  0, 0, 2, 2, 2, 0, 2, 0, 2, 2, 0, 0, 4, 2, 0, 0,
  4, 0, 4, 0, 0, 0, 0, 0, 6, 0, 2, 2, 0, 2, 0, 2,
  4, 0, 0, 0, 6, 0, 0, 2, 0, 2, 0, 0, 0, 0, 2, 2,
  6, 0, 2, 0, 4, 0, 6, 0, 0, 0, 2, 0, 0, 0, 2, 0,
  4, 0, 0, 0, 0, 2, 0, 2, 8, 2, 0, 2, 0, 0, 6, 0,
  0, 4, 2, 0, 0, 0, 0, 2, 0, 0, 0, 0, 2, 2, 2, 0,
  8, 0, 2, 0, 2, 0, 0, 0, 6, 0, 0, 0, 8, 0, 0, 0,
  0, 0, 0, 0, 4, 4, 4, 0, 0, 0, 0, 2, 4, 0, 0, 2,
  6
]

private def refinedThetaCoefficient (principal : Bool) (k : ℕ) : ℕ :=
  (if principal then refinedPrincipalCoefficients else refinedOtherCoefficients)[k]?.getD 0

private def refinedThetaMultiplicity (principal : Bool) (k : ℕ) : ℕ :=
  ((characterThetaTermsUpTo (gaussThetaForm principal) 128).filter
    (fun xy ↦ (gaussThetaForm principal xy.1 xy.2).toNat = k)).card

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem refinedThetaCoefficients_checked :
    ∀ principal : Bool, ∀ k : Fin 129,
      refinedThetaCoefficient principal k = refinedThetaMultiplicity principal k := by
  decide +kernel

theorem refinedThetaPolynomial_eq (principal : Bool) (q : ℂ) :
    (∑ xy ∈ characterThetaTermsUpTo (gaussThetaForm principal) 128,
      q ^ (gaussThetaForm principal xy.1 xy.2).toNat) =
      ∑ k ∈ range 129, (refinedThetaCoefficient principal k : ℂ) * q ^ k := by
  let Q := gaussThetaForm principal
  have hMap : ∀ xy ∈ characterThetaTermsUpTo Q 128, (Q xy.1 xy.2).toNat ∈ range 129 := by
    intro xy hxy
    rw [characterThetaTermsUpTo] at hxy
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hxy).2.2)
  rw [← sum_fiberwise_of_maps_to' hMap (fun k ↦ q ^ k)]
  apply sum_congr rfl
  intro k hk
  rw [sum_const, nsmul_eq_mul]
  rw [refinedThetaCoefficients_checked principal ⟨k, mem_range.mp hk⟩]
  rfl

private theorem refinedThetaMoment_le (principal : Bool) :
    (∑ k ∈ range 129, (k : ℝ) * ‖(refinedThetaCoefficient principal k : ℂ)‖) ≤ 50000 := by
  simp only [← Complex.ofReal_natCast, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
  have h : (∑ k ∈ range 129, k * refinedThetaCoefficient principal k) ≤ 50000 := by
    cases principal <;> decide +kernel
  exact_mod_cast h

private def refinedClipHeat (q : ℤ) : ℤ :=
  max 0 (min (refinedExpScale : ℤ) q)

private theorem refinedClipHeat_eq (q : ℤ) :
    refinedExpValue (refinedClipHeat q) = max 0 (min 1 (refinedExpValue q)) := by
  have hScale : 0 < (refinedExpScale : ℝ) := by norm_num [refinedExpScale]
  have hInv : 0 ≤ (refinedExpScale : ℝ)⁻¹ := inv_nonneg.mpr hScale.le
  simp only [refinedClipHeat, refinedExpValue, Int.cast_max, Int.cast_min,
    Int.cast_zero, Int.cast_natCast, div_eq_mul_inv, max_mul_of_nonneg _ _ hInv,
    min_mul_of_nonneg _ _ hInv, zero_mul, mul_inv_cancel₀ hScale.ne']

private theorem refinedHeat_mem_unit (p : ℕ) (i : Fin 24) :
    0 ≤ refinedPanelHeat p i ∧ refinedPanelHeat p i ≤ 1 := by
  have hScale : 0 ≤ discriminant23ThetaScale :=
    (by unfold refinedThetaScaleApprox; positivity : 0 ≤ refinedThetaScaleApprox).trans
      discriminant23_thetaScale_dyadic_240.1
  exact ⟨Real.exp_nonneg _, Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hScale) (Real.exp_nonneg _))⟩

private theorem refinedClipHeat_bounds {p : ℕ} (hp : p < 128) (i : Fin 24) :
    let r := refinedExpValue (refinedClipHeat (refinedPanelHeatNumerator p i))
    0 ≤ r ∧ r ≤ 1 ∧ |refinedPanelHeat p i - r| ≤ 3 / 10 ^ 65 := by
  rw [refinedClipHeat_eq]
  let r := refinedExpValue (refinedPanelHeatNumerator p i)
  have h : |refinedPanelHeat p i - r| ≤ (3 / 10 ^ 65 : ℝ) := refinedPanelHeat_error hp i
  have hU := refinedHeat_mem_unit p i
  refine ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _), abs_le.mpr ⟨?_, ?_⟩⟩
  · have hUpper : max 0 (min 1 r) ≤ refinedPanelHeat p i + 3 / 10 ^ 65 :=
      max_le (by linarith only [hU.1]) ((min_le_right _ _).trans (by linarith only [(abs_le.mp h).1]))
    linarith only [hUpper]
  · have hLower : refinedPanelHeat p i - 3 / 10 ^ 65 ≤ max 0 (min 1 r) :=
      (le_min (by linarith only [hU.2]) (by linarith only [(abs_le.mp h).2])).trans (le_max_right _ _)
    linarith only [hLower]

theorem gaussianScaled_refinedExpValue (n : ℤ) :
    gaussianScaled ⟨n, 0⟩ refinedExpScale = (refinedExpValue n : ℂ) := by
  simp [gaussianScaled, refinedExpValue, GaussianInt.toComplex_def']

def refinedThetaOfHeat (principal : Bool) (q : ℤ) : ℤ :=
  intFixedPointHorner (fun k ↦ refinedThetaCoefficient principal k)
    (refinedClipHeat q) refinedExpScale 0 129

def refinedPanelThetaNumerator (principal : Bool) (p : ℕ) (i : Fin 24) : ℤ :=
  refinedThetaOfHeat principal (refinedPanelHeatNumerator p i)

def refinedPanelTheta (principal : Bool) (p : ℕ) (i : Fin 24) : ℂ :=
  ∑ xy ∈ characterThetaTermsUpTo (gaussThetaForm principal) 128,
    (refinedPanelHeat p i : ℂ) ^ (gaussThetaForm principal xy.1 xy.2).toNat

/-- The two norm-cutoff theta sums use the same dyadic heat value. -/
theorem refinedPanelTheta_error (principal : Bool) {p : ℕ} (hp : p < 128) (i : Fin 24) :
    ‖refinedPanelTheta principal p i -
      (refinedExpValue (refinedPanelThetaNumerator principal p i) : ℂ)‖ ≤ 1 / 10 ^ 59 := by
  let q : ℂ := (refinedPanelHeat p i : ℂ)
  let h := refinedClipHeat (refinedPanelHeatNumerator p i)
  let v : ℂ := gaussianScaled ⟨h, 0⟩ refinedExpScale
  obtain ⟨hv₀, hv₁, hvE⟩ := refinedClipHeat_bounds hp i
  have hq : ‖q‖ ≤ 1 := by
    dsimp only [q]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (refinedHeat_mem_unit p i).1]
    exact (refinedHeat_mem_unit p i).2
  have hv : ‖v‖ ≤ 1 := by
    dsimp only [v]
    rw [gaussianScaled_refinedExpValue, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hv₀]
    exact hv₁
  have hE : ‖q - v‖ ≤ (3 / 10 ^ 65 : ℝ) := by
    dsimp only [q, v]
    rw [gaussianScaled_refinedExpValue, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact hvE
  have hModel := (norm_polynomial_sub_le_on_unit_disk
    (fun k ↦ (refinedThetaCoefficient principal k : ℂ)) 129 hq hv).trans
      (mul_le_mul (refinedThetaMoment_le principal) hE (norm_nonneg _) (by norm_num))
  have hRound := norm_polynomial_sub_gaussianFixedPointHorner_le
    (fun k ↦ (refinedThetaCoefficient principal k : ℤ)) ⟨h, 0⟩
    (s := refinedExpScale) (by norm_num [refinedExpScale]) hv 0 129
  rw [gaussianFixedPointHorner_real_eq] at hRound
  have hPolynomial : ‖(∑ k ∈ range 129, (refinedThetaCoefficient principal k : ℂ) * v ^ k) -
      (refinedExpValue (refinedPanelThetaNumerator principal p i) : ℂ)‖ ≤
      129 * (2 / (refinedExpScale : ℝ)) := by
    simpa only [zero_add, Int.cast_natCast, Nat.cast_ofNat, v, h, refinedPanelThetaNumerator,
      refinedThetaOfHeat, gaussianScaled_refinedExpValue] using hRound
  unfold refinedPanelTheta
  rw [refinedThetaPolynomial_eq]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (∑ k ∈ range 129,
    (refinedThetaCoefficient principal k : ℂ) * v ^ k) _).trans
    ((add_le_add hModel hPolynomial).trans (by norm_num [refinedExpScale]))

#print axioms refinedThetaPolynomial_eq
#print axioms refinedPanelTheta_error

end
end FieldTarget
