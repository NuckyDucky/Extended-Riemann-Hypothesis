import Discriminant23EulerFrobenius
import RationalPrimePowers

namespace FieldTarget

open IsDedekindDomain NumberField
open scoped NumberField

noncomputable section

local notation "F23" => (discriminant23QuadraticSubfield : Type)
local notation "L23" => Discriminant23GaloisField

private theorem rational_span_absNorm (p : ℕ) :
    (Ideal.span {(p : 𝓞 ℚ)}).absNorm = p := by
  let e := Rat.ringOfIntegersEquiv
  let I : Ideal (𝓞 ℚ) := Ideal.span {(p : 𝓞 ℚ)}
  let J : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hMap : I.map (e : 𝓞 ℚ →+* ℤ) = J := by
    simp [I, J, Ideal.map_span, Set.image_singleton, e]
  have hNorm : I.absNorm = J.absNorm := by
    simp only [Ideal.absNorm_apply, Submodule.cardQuot_apply]
    exact Nat.card_congr (Ideal.quotientEquiv I J e hMap.symm).toEquiv
  rw [show (Ideal.span {(p : 𝓞 ℚ)}).absNorm = I.absNorm by rfl, hNorm]
  simp [J, Ideal.absNorm_span_singleton]

private def rationalPrimeOfNat (p : ℕ) (hp : p.Prime) : HeightOneSpectrum (𝓞 ℚ) :=
  ⟨Ideal.span {(p : 𝓞 ℚ)}, Ideal.isPrime_of_irreducible_absNorm
    (by simpa only [rational_span_absNorm] using (Nat.prime_iff.mp hp).irreducible),
    fun h ↦ hp.ne_zero (by simpa only [h, Ideal.absNorm_bot] using
      (rational_span_absNorm p).symm)⟩

/-- Coefficient of the *positive* logarithmic derivative of the averaged
two class factors, with the single ramified rational prime omitted. -/
def discriminant23UnramifiedLogDerivCoeff (n : ℕ) : ℂ :=
  if h : IsPrimePow n then
    if n.minFac = 23 then 0 else
      -(Real.log n.minFac : ℂ) * discriminant23RationalEulerLogCoeff
        (rationalPrimeOfNat n.minFac (Nat.minFac_prime h.ne_one)) (Nat.log n.minFac n)
  else 0

theorem discriminant23_unramifiedLogDerivCoeff_bound (p : ℕ) (hp : p.Prime)
    (k : ℕ) (hk : 0 < k) :
    ‖discriminant23UnramifiedLogDerivCoeff (p ^ k)‖ ≤ 2 * Real.log p := by
  classical
  have hPow : IsPrimePow (p ^ k) := (isPrimePow_nat_iff _).mpr ⟨p, k, hp, hk, rfl⟩
  have hLog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
  by_cases h23 : p = 23
  · have hMin : (p ^ k).minFac = 23 := (hp.pow_minFac hk.ne').trans h23
    simp only [discriminant23UnramifiedLogDerivCoeff, dite_eq_left hPow,
      ite_eq_left hMin, norm_zero]
    positivity
  · simp only [discriminant23UnramifiedLogDerivCoeff, dite_eq_left hPow,
      hp.pow_minFac hk.ne', ite_eq_right h23, Nat.log_pow hp.one_lt]
    let v := rationalPrimeOfNat p hp
    have hV : v.asIdeal.absNorm ≠ 23 := (rational_span_absNorm p).trans_ne h23
    obtain ⟨Q⟩ := (inferInstance : Nonempty (v.asIdeal.primesOver (𝓞 F23)))
    let q : HeightOneSpectrum (𝓞 F23) :=
      ⟨Q.val, Q.property.1, Ideal.ne_bot_of_mem_primesOver v.ne_bot Q.property⟩
    obtain ⟨W⟩ := (inferInstance : Nonempty (q.asIdeal.primesOver (𝓞 L23)))
    let P : HeightOneSpectrum (𝓞 L23) :=
      ⟨W.val, W.property.1, Ideal.ne_bot_of_mem_primesOver q.ne_bot W.property⟩
    have h := discriminant23_rationalEulerLogCoeff_norm_le v hV q P Q.property.2 W.property.2
      (discriminant23RationalFrobenius P) (discriminant23RationalFrobenius_isArith P) k
    change ‖-(Real.log p : ℂ) * discriminant23RationalEulerLogCoeff v k‖ ≤ 2 * Real.log p
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hLog, mul_comm 2]
    exact mul_le_mul_of_nonneg_left h hLog

/-- The higher prime powers of the actual unramified class coefficient
give a holomorphic correction strictly to the right of the critical line. -/
theorem discriminant23_unramifiedPrimePowerCorrection_analytic :
    AnalyticOnNhd ℂ (RationalPrimePowers.correction discriminant23UnramifiedLogDerivCoeff)
      {s : ℂ | 1 / 2 < s.re} :=
  RationalPrimePowers.correction_analyticOnNhd (by norm_num : (0 : ℝ) ≤ 2)
    (fun p hp k hk ↦ discriminant23_unramifiedLogDerivCoeff_bound p hp k (by omega))

/-- The unramified full logarithmic-derivative series splits into its prime
terms and a correction that is analytic on the right half of the strip. -/
theorem discriminant23_unramifiedPrime_hasSum_sub_correction {s v : ℂ}
    (hs : 1 / 2 < s.re) (hv : LSeriesHasSum discriminant23UnramifiedLogDerivCoeff s v) :
    LSeriesHasSum (RationalPrimePowers.primeCoefficients discriminant23UnramifiedLogDerivCoeff)
      s (v - RationalPrimePowers.correction discriminant23UnramifiedLogDerivCoeff s) := by
  refine RationalPrimePowers.prime_hasSum_sub_correction (by norm_num : (0 : ℝ) ≤ 2)
    (fun p hp k hk ↦ discriminant23_unramifiedLogDerivCoeff_bound p hp k (by omega))
    (fun n hn ↦ ?_) hs hv
  simp only [discriminant23UnramifiedLogDerivCoeff, dite_eq_right hn]

#print axioms discriminant23_unramifiedLogDerivCoeff_bound
#print axioms discriminant23_unramifiedPrimePowerCorrection_analytic
#print axioms discriminant23_unramifiedPrime_hasSum_sub_correction

end
end FieldTarget
