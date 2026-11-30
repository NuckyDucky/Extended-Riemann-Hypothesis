import TwoCutoffContourInversion
import Discriminant23CubicGcd
import DedekindDiscriminant23DirichletReduction
import Discriminant23PrimeMellin

/-! The marked discriminant-23 series, read through the cutoff contour.
The contour gives the signed score of the cubic gcd criterion. -/

namespace SuperZetaResearch.Discriminant23SplitMass

open ArtinPrimitiveRootsConjecture Complex FieldTarget Finset IsDedekindDomain NumberField
  RampPrimeWindow Set
open scoped ArithmeticFunction.vonMangoldt Classical NumberField
open private galois_unramified_prime_count from DedekindGaloisSplitCells
open private inertiaDegIn_rat_eq from Discriminant23FactorialTwoCutoff
open private discriminant23_not_dvd_discr from Discriminant23CubicRootTrace
open private zetaContinuation zetaContinuation_spec regularization regularization_spec
  regularization_one from DedekindRelativeRampArea

noncomputable section

local notation "F23" => (discriminant23QuadraticSubfield : Type)
local notation "L23" => Discriminant23GaloisField

private theorem split_iff_inertiaDegIn (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K]
    {p : ℕ} (hp : p.Prime) (hdisc : ¬ (p : ℤ) ∣ discr K) :
    (Ideal.span {(p : 𝓞 ℚ)}).inertiaDegIn (𝓞 K) = 1 ↔ rationalPrimeSplitsCompletely K p := by
  rw [inertiaDegIn_rat_eq K hp]
  have hcount := galois_unramified_prime_count K hp hdisc
  change _ ↔ ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).ncard = Module.finrank ℚ K
  constructor
  · intro h
    simpa only [h, mul_one] using hcount
  · intro h
    apply Nat.eq_of_mul_eq_mul_left (show 0 < Module.finrank ℚ K from Module.finrank_pos)
    simpa only [h, mul_one] using hcount

theorem relativeGoodPrimeScore_eq_twice_classLogWeight (p : ℕ) :
    relativeGoodPrimeScore F23 L23 p = 2 * discriminant23PrimeLogWeight p := by
  let : Algebra.IsQuadraticExtension ℚ F23 := ⟨discriminant23QuadraticSubfield_finrank⟩
  by_cases hp : p.Prime
  · by_cases h23 : p = 23
    · subst p
      have hbad : ¬ relativeGoodPrime F23 L23 23 := by
        intro h
        apply h.2.1
        rw [discriminant23_quadratic_discriminant]
        norm_num
      norm_num [relativeGoodPrimeScore, hbad, discriminant23PrimeLogWeight,
        RationalPrimePowers.primeCoefficients, discriminant23UnramifiedLogDerivCoeff]
    let J := cutoffRationalPrime hp
    have hNorm : J.asIdeal.absNorm = p := cutoffRationalSpan_absNorm p
    have hNorm23 := hNorm.trans_ne h23
    obtain ⟨Q⟩ := (inferInstance : Nonempty (J.asIdeal.primesOver (𝓞 F23)))
    let q : HeightOneSpectrum (𝓞 F23) :=
      ⟨Q.val, Q.property.1, Ideal.ne_bot_of_mem_primesOver J.ne_bot Q.property⟩
    let hq : q.asIdeal.LiesOver J.asIdeal := Q.property.2
    obtain ⟨R⟩ := (inferInstance : Nonempty (q.asIdeal.primesOver (𝓞 L23)))
    let P : HeightOneSpectrum (𝓞 L23) :=
      ⟨R.val, R.property.1, Ideal.ne_bot_of_mem_primesOver q.ne_bot R.property⟩
    let hP : P.asIdeal.LiesOver q.asIdeal := R.property.2
    let : P.asIdeal.LiesOver J.asIdeal := Ideal.LiesOver.trans _ q.asIdeal _
    let : J.asIdeal.IsMaximal := J.isMaximal
    let : q.asIdeal.IsPrime := q.isPrime
    let : P.asIdeal.IsPrime := P.isPrime
    have hF : (Ideal.span {(p : 𝓞 ℚ)}).inertiaDegIn (𝓞 F23) =
        q.asIdeal.inertiaDeg (𝓞 ℚ) :=
      Ideal.inertiaDegIn_eq_inertiaDeg J.asIdeal q.asIdeal Gal(F23/ℚ)
    have hL : (Ideal.span {(p : 𝓞 ℚ)}).inertiaDegIn (𝓞 L23) =
        P.asIdeal.inertiaDeg (𝓞 ℚ) :=
      Ideal.inertiaDegIn_eq_inertiaDeg J.asIdeal P.asIdeal Gal(L23/ℚ)
    have hd := discriminant23_not_dvd_discr hp h23
    have hEuler := discriminant23_rationalEulerLogCoeff_eq J q P hq hP
      (discriminant23_quadratic_unramified_at_rat_prime J hNorm23 q hq) 1
    simp only [Nat.dvd_one, ← hF, ← hL, split_iff_inertiaDegIn F23 hp hd.1,
      split_iff_inertiaDegIn L23 hp hd.2] at hEuler
    have hCoeff := discriminant23_fullLogDerivCoeff_primePower J 1 Nat.one_pos
    rw [pow_one, hNorm, hEuler] at hCoeff
    have hUnram : discriminant23FullLogDerivCoeff p = discriminant23UnramifiedLogDerivCoeff p := by
      simp [discriminant23FullLogDerivCoeff, discriminant23RamifiedLogDerivCoeff, hp.minFac_eq, h23]
    rw [hUnram] at hCoeff
    have hPrime : discriminant23PrimeLogWeight p = (discriminant23UnramifiedLogDerivCoeff p).re := by
      simp [discriminant23PrimeLogWeight, RationalPrimePowers.primeCoefficients, hp]
    rw [relativeGoodPrimeScore, ite_eq_left ⟨hp, hd⟩,
      relativeDedekindPrimeScore_of_splitTower F23 L23 hp hd.1 hd.2,
      discriminant23QuadraticSubfield_finrank, discriminant23_galois_field_finrank, hPrime, hCoeff]
    by_cases ht : rationalPrimeSplitsCompletely L23 p
    · have hb := rationalPrimeSplitsCompletely_of_tower F23 L23 hp hd.1 hd.2 ht
      norm_num [hb, ht, Complex.mul_re, Complex.sub_re, Complex.log_re]
      ring
    · by_cases hb : rationalPrimeSplitsCompletely F23 p <;>
        norm_num [hb, ht, Complex.mul_re, Complex.sub_re, Complex.log_re]
  · have hbad : ¬ relativeGoodPrime F23 L23 p := fun h ↦ hp h.1
    simp [relativeGoodPrimeScore, hbad, discriminant23PrimeLogWeight,
      RationalPrimePowers.primeCoefficients, hp]

private def classPrimeWeight (n : ℕ) : ℝ :=
  -discriminant23PrimeLogWeight n / Λ n

private theorem classPrimeWeight_coeff (n : ℕ) :
    Λ n * (-classPrimeWeight n) = discriminant23PrimeLogWeight n := by
  by_cases hp : n.Prime
  · have hLog : Real.log (n : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
    rw [classPrimeWeight, ArithmeticFunction.vonMangoldt_apply_prime hp, neg_div, neg_neg,
      mul_div_cancel₀ _ hLog]
  · simp [classPrimeWeight, discriminant23PrimeLogWeight, RationalPrimePowers.primeCoefficients, hp]

private theorem classPrimeWeight_hasSum (s : ℂ) (hs : 1 < s.re) :
    LSeriesHasSum (coefficients classPrimeWeight) s
      (discriminant23PrimeLogCorrection s - logDeriv discriminant23ClassFactor s) := by
  have h : coefficients classPrimeWeight = -(fun n ↦ (discriminant23PrimeLogWeight n : ℂ)) := by
    funext n
    have hn := classPrimeWeight_coeff n
    rw [mul_neg, neg_eq_iff_eq_neg] at hn
    simp only [coefficients, Pi.neg_apply, hn, ofReal_neg]
  rw [h]
  simpa only [neg_sub] using
    (discriminant23_classFactor_primeLogDeriv_hasSum hs).neg

/-- The signed prime window reconstructed from the continued class factor
on the initial line. The subtracted terms are the known higher powers and
the prime at the discriminant. -/
def classPrimeContourReading (c u : ℝ) : ℝ :=
  (exp ((c : ℂ) * (u : ℂ)) * ∫ t : ℝ, exp ((↑(2 * Real.pi * t * u) : ℂ) * I) *
    twoCutoffContour (fun s ↦ discriminant23PrimeLogCorrection s -
      logDeriv discriminant23ClassFactor s) c t).re

theorem classPrimeContourReading_eq_score {c : ℝ} (hc : 1 < c) (u : ℝ) :
    relativeGoodTwoCutoffScore F23 L23 (Real.exp u) = 2 * classPrimeContourReading c u := by
  have hInv := congrArg Complex.re (twoCutoffRamp_eq_contour hc classPrimeWeight_hasSum u)
  have h := twoCutoffRamp_eq_sum (fun n ↦ -classPrimeWeight n) (Real.exp_pos u).le
  change twoCutoffRamp (fun n ↦ -classPrimeWeight n) (Real.exp u) = classPrimeContourReading c u at hInv
  rw [← hInv, h, relativeGoodTwoCutoffScore, mul_sum]
  apply sum_congr rfl
  intro n _
  rw [relativeGoodPrimeScore_eq_twice_classLogWeight, classPrimeWeight_coeff, mul_assoc]

/-- The two previously checked rounding inequalities compare the closed
integer ratio with the analytic reading, uniformly in the cutoff. -/
theorem ratio_contour_error {c u : ℝ} (hc : 1 < c) (hx : 2 ≤ Real.exp u) :
    let x := Real.exp u
    let normalized := (Real.log (cubicCutoffModulus x) -
      Real.log (cubicCutoffGcdIndex x)) / (⌊x / 2⌋₊ : ℝ);
    (-30) * Real.log (2 * x) ≤ normalized - 2 * classPrimeContourReading c u ∧
      normalized - 2 * classPrimeContourReading c u ≤ 20 * Real.log (2 * x) := by
  let x := Real.exp u
  have ha := discriminant23FactorialTwoCutoff_error hx
  have hb := discriminant23CutoffIndexRatio_error hx
  have hM : 0 < cubicCutoffModulus x := by
    rw [cubicCutoffModulus_eq_product (Real.exp_pos u).le]
    exact prod_pos fun p hp ↦ pow_pos ((mem_filter.mp hp).2.1.pos) _
  have hD : 0 < cubicCutoffGcdIndex x := by
    rw [← cubicCutoffQuotientIndex_eq_gcd_index (Real.exp_pos u).le,
      cubicCutoffQuotientIndex_eq_product (Real.exp_pos u).le]
    exact prod_pos fun p hp ↦ pow_pos ((mem_filter.mp hp).2.1.pos) _
  dsimp only at ha hb ⊢
  rw [classPrimeContourReading_eq_score hc u] at ha
  rw [discriminant23CutoffIndexRatio_eq_cubic_gcd (Real.exp_pos u).le,
    Real.log_div (Nat.cast_ne_zero.mpr hM.ne') (Nat.cast_ne_zero.mpr hD.ne')] at hb
  exact ⟨by linarith only [ha.2, hb.1], by linarith only [ha.1, hb.2]⟩

def CofinalClassContourBound (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ > 0, ∃ C > 0, ∀ U₀ : ℝ,
    ∃ U ≥ U₀, ∀ u ∈ Icc U ((1 + δ) * U),
      2 * classPrimeContourReading c u ≤ C * Real.exp ((1 / 2 + ε) * u)

private theorem base_regularization_ne_zero (hBase : DedekindZetaRH F23)
    (s : ℂ) (hs : 1 / 2 < s.re) : regularization F23 s ≠ 0 := by
  by_cases hs1 : s = 1
  · rw [hs1, regularization_one]
    exact_mod_cast dedekindZeta_residue_ne_zero F23
  rw [(regularization_spec F23).2 s hs1]
  apply mul_ne_zero (sub_ne_zero.mpr hs1)
  by_cases hhi : s.re < 1
  · intro hz
    exact hs.ne' (hBase _ (zetaContinuation_spec F23).1 s (by linarith) hhi hz)
  · obtain ⟨W, hW, _, hFree⟩ := exists_dedekind_continuation_with_zero_control F23
    exact continuation_ne_zero_above (zetaContinuation_spec F23).1 hW hFree (by linarith) hs1

theorem discriminant23RH_of_class_contour_bound {c : ℝ} (hc : 1 < c)
    (hBase : DedekindZetaRH F23) (hWindow : CofinalClassContourBound c) :
    DedekindZetaRH L23 := by
  let : Algebra.IsQuadraticExtension ℚ F23 := ⟨discriminant23QuadraticSubfield_finrank⟩
  apply dedekindZetaRH_of_relative_two_cutoff_area_of_base_regularized_ne_zero F23 L23
    (base_regularization_ne_zero hBase)
  apply relativeDedekindTwoCutoffArea_of_factorial_cutoff_bound F23 L23
    (fun x ↦ factorialRemainderContent ⌊2 * x⌋₊)
    (fun x _ ↦ discriminant23_cutoff_split_mask x)
  intro ε hε
  obtain ⟨δ, hδ, C, hC, h⟩ := hWindow ε hε
  refine ⟨δ, hδ, C, hC, fun U₀ ↦ ?_⟩
  obtain ⟨U, hU, hW⟩ := h (max U₀ (Real.log 2))
  refine ⟨U, (le_max_left _ _).trans hU, fun u hu ↦ ?_⟩
  have hx : (2 : ℝ) ≤ Real.exp u := calc
    _ = Real.exp (Real.log 2) := (Real.exp_log (by norm_num : (0 : ℝ) < 2)).symm
    _ ≤ _ := Real.exp_le_exp.mpr ((le_max_right _ _).trans (hU.trans hu.1))
  have hRounding := (discriminant23FactorialTwoCutoff_error hx).1
  rw [classPrimeContourReading_eq_score hc u] at hRounding
  exact (sub_nonneg.mp hRounding).trans (hW u hu)

theorem discriminant23RH_of_mod23_and_class_contour_bound {c : ℝ} (hc : 1 < c)
    (hDirichlet : ∀ χ : DirichletCharacter ℂ 23, StripZerosOnLine χ.LFunction)
    (hWindow : CofinalClassContourBound c) : DedekindZetaRH L23 := by
  exact discriminant23RH_of_class_contour_bound hc
    (dedekindZetaRH_of_cyclotomic_embedding 23 F23 discriminant23_cyclotomicEmbedding hDirichlet)
    hWindow

#print axioms relativeGoodPrimeScore_eq_twice_classLogWeight
#print axioms classPrimeContourReading_eq_score
#print axioms ratio_contour_error
#print axioms discriminant23RH_of_class_contour_bound
#print axioms discriminant23RH_of_mod23_and_class_contour_bound

end
end SuperZetaResearch.Discriminant23SplitMass
