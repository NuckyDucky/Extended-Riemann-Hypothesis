import DedekindRationalLogDerivative
import DedekindZetaRegularization
import RationalPrimePowers
import DyadicPoleData
import DyadicWindowArea
import Mathlib.NumberTheory.LSeries.Linearity

/-! A positive-area criterion for the Dedekind zeta of an arbitrary number
field. The Landau window argument is Alpöge's. The signed coefficient is the
rational von Mangoldt coefficient minus the field's coefficient at the same norm. -/

namespace FieldTarget

open ArtinPrimitiveRootsConjecture Complex DyadicPrimeWindow Finset
open scoped Classical ComplexConjugate

noncomputable section

variable (K : Type*) [Field K] [NumberField K]

private def signedCoeff (n : ℕ) : ℂ :=
  ((ArithmeticFunction.vonMangoldt n - numberFieldMangoldt K n : ℝ) : ℂ)

/-- The signed prime score used in the dyadic shell. -/
def dedekindPrimeScore (n : ℕ) : ℝ :=
  (RationalPrimePowers.primeCoefficients (signedCoeff K) n).re

/-- In the prime-only window a prime contributes its log times one minus the
number of degree-one primes above it. -/
theorem dedekindPrimeScore_prime {p : ℕ} (hp : p.Prime) :
    dedekindPrimeScore K p = (1 - (residueDegreeMass K p 1 : ℝ)) * Real.log p := by
  have h := numberFieldMangoldt_primePower K hp (k := 1) (by decide)
  rw [pow_one] at h
  simp only [dedekindPrimeScore, RationalPrimePowers.primeCoefficients, Set.indicator_apply,
    Set.mem_ofPred_eq, ite_eq_left hp, signedCoeff, Complex.ofReal_re,
    ArithmeticFunction.vonMangoldt_apply_prime hp, h]
  ring

theorem dedekindPrimeScore_nonprime {n : ℕ} (hn : ¬ n.Prime) :
    dedekindPrimeScore K n = 0 := by
  simp [dedekindPrimeScore, RationalPrimePowers.primeCoefficients, hn]

/-- The window sums the signed degree-one count over the rational primes in
`[x/2, x)`. The rational prime power terms have already been removed. -/
theorem dedekindPrimeWindow_eq_sum {x : ℝ} (hx : 0 ≤ x) :
    window (dedekindPrimeScore K) x =
      ∑ p ∈ ((range (⌊x⌋₊ + 1)).filter
        (fun n : ℕ ↦ x / 2 ≤ (n : ℝ) ∧ (n : ℝ) < x)).filter Nat.Prime,
        (1 - (residueDegreeMass K p 1 : ℝ)) * Real.log p := by
  let S := (range (⌊x⌋₊ + 1)).filter (fun n : ℕ ↦ x / 2 ≤ (n : ℝ) ∧ (n : ℝ) < x)
  have hSum : window (dedekindPrimeScore K) x = ∑ p ∈ S, dedekindPrimeScore K p :=
    window_eq_sum _ hx
  rw [hSum, sum_filter (s := S) Nat.Prime]
  apply sum_congr rfl
  intro p _
  by_cases hp : p.Prime
  · rw [ite_eq_left hp, dedekindPrimeScore_prime K hp]
  · rw [ite_eq_right hp, dedekindPrimeScore_nonprime K hp]

private theorem signedCoeff_supported (n : ℕ) (hn : ¬ IsPrimePow n) : signedCoeff K n = 0 := by
  simp [signedCoeff, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hn,
    numberFieldMangoldt_off_primePowers K hn]

private theorem signedCoeff_le (p : ℕ) (hp : p.Prime) (k : ℕ) (hk : 2 ≤ k) :
    ‖signedCoeff K (p ^ k)‖ ≤ ((Module.finrank ℚ K : ℝ) + 1) * Real.log p := by
  have hk' : 0 < k := by omega
  have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
  have hmass : (residueDegreeMass K p k : ℝ) ≤ Module.finrank ℚ K := by
    exact_mod_cast residueDegreeMass_le_finrank K hp k
  have hnonneg : 0 ≤ (residueDegreeMass K p k : ℝ) * Real.log p :=
    mul_nonneg (Nat.cast_nonneg _) hlog
  rw [signedCoeff, ArithmeticFunction.vonMangoldt_apply_pow hk'.ne',
    ArithmeticFunction.vonMangoldt_apply_prime hp, numberFieldMangoldt_primePower K hp hk',
    Complex.ofReal_sub]
  calc
    _ ≤ ‖(Real.log p : ℂ)‖ + ‖(((residueDegreeMass K p k : ℝ) * Real.log p : ℝ) : ℂ)‖ :=
      norm_sub_le _ _
    _ = ((residueDegreeMass K p k : ℝ) + 1) * Real.log p := by
      simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog,
        abs_of_nonneg hnonneg]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hlog

private theorem primeScore_eq :
    (fun n ↦ (dedekindPrimeScore K n : ℂ)) =
      RationalPrimePowers.primeCoefficients (signedCoeff K) := by
  funext n
  by_cases hn : n.Prime <;>
    simp [dedekindPrimeScore, RationalPrimePowers.primeCoefficients, signedCoeff, hn]

private theorem signedCoeff_hasSum {Z R : ℂ → ℂ} (hZ : IsDedekindZeta K Z)
    (hR : ∀ w ≠ 1, R w = (w - 1) * Z w) {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (signedCoeff K) s (logDeriv R s - logDeriv riemannZetaRegularized s) := by
  obtain ⟨hKne, hK⟩ := dedekindZeta_ne_zero_and_numberFieldMangoldt_hasSum K hs
  have hQ := (ArithmeticFunction.LSeriesSummable_vonMangoldt hs).LSeriesHasSum
  rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs, neg_div,
    ← logDeriv_apply] at hQ
  rw [logDeriv_dedekind_regularization_sub_riemann hZ hR hs hKne
    (riemannZeta_ne_zero_of_one_lt_re hs)]
  convert hQ.sub hK using 1
  · funext n
    exact Complex.ofReal_sub _ _
  · ring

private theorem dedekindPrimePoleData (hRH : RiemannHypothesis) {Z R : ℂ → ℂ}
    (hZ : IsDedekindZeta K Z) (hRdiff : Differentiable ℂ R)
    (hR : ∀ w ≠ 1, R w = (w - 1) * Z w) :
    Deduction.PoleData (logWindow (dedekindPrimeScore K) (1 / 2))
      (fun z ↦ correctedTransform R
        (logDeriv riemannZetaRegularized + RationalPrimePowers.correction (signedCoeff K))
        (z + ((1 / 2 : ℝ) : ℂ))) (shiftedZeros R (1 / 2)) := by
  have hC : 0 ≤ (Module.finrank ℚ K : ℝ) + 1 := by positivity
  have hAnon : AnalyticOnNhd ℂ (logDeriv riemannZetaRegularized) {s : ℂ | 1 / 2 < s.re} := by
    intro s hs
    have hA := differentiable_riemannZetaRegularized.analyticAt s
    exact hA.deriv.div hA (riemannZetaRegularized_ne_zero hRH hs)
  have hRne : R 2 ≠ 0 := by
    rw [hR 2 (by norm_num), hZ.2 2 (by norm_num)]
    exact mul_ne_zero (by norm_num) (dedekindZeta_ne_zero_and_numberFieldMangoldt_hasSum K (by norm_num)).1
  apply poleData_of_hasSum (by norm_num) (fun s _ ↦ hRdiff.analyticAt s)
    (hAnon.add (RationalPrimePowers.correction_analyticOnNhd hC (signedCoeff_le K)))
    ⟨2, by norm_num, hRne⟩
  intro s hs
  rw [primeScore_eq K, Pi.add_apply, ← sub_sub]
  apply RationalPrimePowers.prime_hasSum_sub_correction hC (signedCoeff_le K)
    (signedCoeff_supported K) (by linarith)
  exact signedCoeff_hasSum K hZ hR hs

/-- Arbitrarily late positive-area bounds at a given exponent give the
corresponding zero bound. The field zeta is the actual ideal-counting continuation. -/
theorem dedekindZeta_zero_re_le_of_cofinal_positive_area
    {Z : ℂ → ℂ} (hZ : IsDedekindZeta K Z) (hRH : RiemannHypothesis)
    {κ δ : ℝ} (hκ : 0 < κ) (hκ₁ : κ < 1) (hδ : 0 < δ)
    (hArea : ∀ U₀ : ℝ, ∃ U ≥ U₀,
      windowPositiveArea (logWindow (dedekindPrimeScore K) (1 / 2)) 0 δ U ≤ Real.exp (κ * U))
    {w : ℂ} (hw : w ≠ 1) (hzero : Z w = 0) : w.re ≤ 1 / 2 + κ := by
  obtain ⟨R, hRdiff, hR⟩ := exists_entire_dedekind_regularization hZ
  have hPole := dedekindPrimePoleData K hRH hZ hRdiff hR
  by_contra! hre
  let z : ℂ := w - ((1 / 2 : ℝ) : ℂ)
  have hzre : κ < z.re := by
    simp only [z, Complex.sub_re, Complex.ofReal_re]
    linarith
  have hz : z ∈ shiftedZeros R (1 / 2) := by
    refine ⟨hκ.trans hzre, ?_⟩
    have hBack : z + ((1 / 2 : ℝ) : ℂ) = w := sub_add_cancel w _
    rw [hBack, hR w hw, hzero, mul_zero]
  exact (not_le_of_gt hzre)
    (Deduction.landau_window hPole hκ hκ₁ hδ (windowHypU_of_cofinal_area hPole hκ.le hArea) z hz)

/-- For every slack exponent, a logarithmic window length factor admits
arbitrarily late starts below the positive-area budget. -/
def DedekindCofinalPositiveArea : Prop :=
  ∀ κ : ℝ, 0 < κ → κ < 1 / 2 → ∃ δ > 0, ∀ U₀ : ℝ, ∃ U ≥ U₀,
    windowPositiveArea (logWindow (dedekindPrimeScore K) (1 / 2)) 0 δ U ≤ Real.exp (κ * U)

/-- Ordinary RH and the cofinal positive-area bound imply the critical-line
statement for a field, including fields with mixed signature. -/
theorem dedekindZetaRH_of_cofinal_positive_area
    (hRH : RiemannHypothesis) (hArea : DedekindCofinalPositiveArea K) : DedekindZetaRH K := by
  obtain ⟨Z, hZ, hReflect⟩ := exists_dedekind_continuation_with_reflection K
  apply (dedekindZetaRH_iff_strip hZ).mpr
  have hRight (w : ℂ) (hgt : 1 / 2 < w.re) (hlt : w.re < 1) (hz : Z w = 0) : False := by
    let κ := (w.re - 1 / 2) / 2
    have hk : 0 < κ := by dsimp [κ]; linarith
    have hk' : κ < 1 / 2 := by dsimp [κ]; linarith
    obtain ⟨δ, hδ, hW⟩ := hArea κ hk hk'
    have hw : w ≠ 1 := by rintro rfl; norm_num at hlt
    have hbound := dedekindZeta_zero_re_le_of_cofinal_positive_area K hZ hRH hk
      (by linarith) hδ hW hw hz
    dsimp [κ] at hbound
    linarith
  intro w hw0 hw1 hz
  apply le_antisymm (le_of_not_gt (fun hgt ↦ hRight w hgt hw1 hz))
  by_contra! hlt
  have hMirrorRe : (1 - conj w).re = 1 - w.re := by simp
  exact hRight (1 - conj w) (by rw [hMirrorRe]; linarith)
    (by rw [hMirrorRe]; linarith) (hReflect w hw0 hw1 hz)

#print axioms dedekindPrimeScore_prime
#print axioms dedekindPrimeScore_nonprime
#print axioms dedekindPrimeWindow_eq_sum
#print axioms dedekindPrimePoleData
#print axioms dedekindZeta_zero_re_le_of_cofinal_positive_area
#print axioms dedekindZetaRH_of_cofinal_positive_area

end
end FieldTarget
