import Discriminant23CubicRootTrace
import DedekindRelativePrimePrefix
import Discriminant23PrimeMellin

namespace SuperZetaResearch.Discriminant23SplitMass

open ArtinPrimitiveRootsConjecture Complex FieldTarget Finset IsDedekindDomain NumberField
  Set
open scoped ArithmeticFunction.vonMangoldt Classical NumberField
open private galois_unramified_prime_count from DedekindGaloisSplitCells
open private inertiaDegIn_rat_eq from Discriminant23FactorialTwoCutoff
open private discriminant23_not_dvd_discr from Discriminant23CubicRootTrace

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

#print axioms relativeGoodPrimeScore_eq_twice_classLogWeight

end
end SuperZetaResearch.Discriminant23SplitMass
