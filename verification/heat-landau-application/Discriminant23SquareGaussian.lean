import Discriminant23HeatLandau
import S3PrimePowerHarvest

/-! The exact Adams square relation is an additional signed inequality.
It retains the transposition contribution instead of estimating it absolutely. -/
namespace FieldTarget
open Complex IsDedekindDomain NumberField
open scoped NumberField BigOperators Classical
noncomputable section

theorem fullHeatCoeff_square_adams
    (p : HeightOneSpectrum (𝓞 ℚ)) (hp : p.asIdeal.absNorm ≠ 23)
    (q : HeightOneSpectrum (𝓞 (discriminant23QuadraticSubfield : Type)))
    (P : HeightOneSpectrum (𝓞 Discriminant23GaloisField))
    (hq : q.asIdeal.LiesOver p.asIdeal) (hP : P.asIdeal.LiesOver q.asIdeal)
    (σ : Gal(Discriminant23GaloisField/ℚ))
    (hσ : IsArithFrobAt (𝓞 ℚ) σ P.asIdeal) :
    fullHeatCoeff (p.asIdeal.absNorm^2) =
      fullHeatCoeff p.asIdeal.absNorm -
        Real.log p.asIdeal.absNorm*(1-(discriminant23PermutationSign σ:ℝ)) := by
  have h1 := fullHeatCoeff_trace p hp q P hq hP σ hσ 1 (by decide)
  simp only [pow_one] at h1
  rw [fullHeatCoeff_trace p hp q P hq hP σ hσ 2 (by decide),h1,
    (discriminant23_standardTrace_adams σ).1]
  push_cast
  ring

theorem fullHeatCoeff_square_le_at_place
    (p : HeightOneSpectrum (𝓞 ℚ)) (hp : p.asIdeal.absNorm ≠ 23)
    (q : HeightOneSpectrum (𝓞 (discriminant23QuadraticSubfield : Type)))
    (P : HeightOneSpectrum (𝓞 Discriminant23GaloisField))
    (hq : q.asIdeal.LiesOver p.asIdeal) (hP : P.asIdeal.LiesOver q.asIdeal)
    (σ : Gal(Discriminant23GaloisField/ℚ))
    (hσ : IsArithFrobAt (𝓞 ℚ) σ P.asIdeal) :
    fullHeatCoeff (p.asIdeal.absNorm^2) ≤ fullHeatCoeff p.asIdeal.absNorm := by
  have hSign : ∀ g : Equiv.Perm (Fin 3), ((Equiv.Perm.sign g : ℤˣ):ℤ) ≤ 1 := by decide +kernel
  have hS : (discriminant23PermutationSign σ:ℝ) ≤ 1 := by
    exact_mod_cast hSign (discriminant23GaloisPermutation σ)
  have hlog := Real.log_nonneg (show (1:ℝ) ≤ p.asIdeal.absNorm by
    exact_mod_cast (ratPrimeAbsNorm_prime p).one_lt.le)
  rw [fullHeatCoeff_square_adams p hp q P hq hP σ hσ]
  exact sub_le_self _ (mul_nonneg hlog (sub_nonneg.mpr hS))

private theorem square_ratPrime_exists {p : ℕ} (hp : p.Prime) :
    ∃ q : HeightOneSpectrum (𝓞 ℚ), q.asIdeal.absNorm = p := by
  have hNorm : (Ideal.span {(p:𝓞 ℚ)}).absNorm = p := by
    rw [Ideal.absNorm_span_natCast,RingOfIntegers.rank,Module.finrank_self,pow_one]
  have hPrime : (Ideal.span {(p:𝓞 ℚ)}).IsPrime := by
    apply Ideal.isPrime_of_irreducible_absNorm
    rw [hNorm]
    exact (Nat.prime_iff.mp hp).irreducible
  have hNe : (Ideal.span {(p:𝓞 ℚ)}) ≠ ⊥ := by
    intro h
    rw [h,Ideal.absNorm_bot] at hNorm
    exact hp.ne_zero hNorm.symm
  exact ⟨⟨_,hPrime,hNe⟩,hNorm⟩

theorem fullHeatCoeff_square_le (p : ℕ) (hp : p.Prime) :
    fullHeatCoeff (p^2) ≤ fullHeatCoeff p := by
  obtain ⟨v,hv⟩ := square_ratPrime_exists hp
  by_cases h23 : p=23
  · have hV : v.asIdeal.absNorm=23 := hv.trans h23
    have h1 := fullHeatCoeff_ramified v hV 1 (by decide)
    have h2 := fullHeatCoeff_ramified v hV 2 (by decide)
    rw [hv,pow_one] at h1
    rw [hv] at h2
    rw [h1,h2]
  · have hV : v.asIdeal.absNorm ≠ 23 := hv.trans_ne h23
    obtain ⟨Q⟩ := (inferInstance : Nonempty (v.asIdeal.primesOver (𝓞 (discriminant23QuadraticSubfield : Type))))
    let q : HeightOneSpectrum (𝓞 (discriminant23QuadraticSubfield : Type)) :=
      ⟨Q.val,Q.property.1,Ideal.ne_bot_of_mem_primesOver v.ne_bot Q.property⟩
    obtain ⟨W⟩ := (inferInstance : Nonempty (q.asIdeal.primesOver (𝓞 Discriminant23GaloisField)))
    let P : HeightOneSpectrum (𝓞 Discriminant23GaloisField) :=
      ⟨W.val,W.property.1,Ideal.ne_bot_of_mem_primesOver q.ne_bot W.property⟩
    simpa only [hv] using fullHeatCoeff_square_le_at_place v hV q P Q.property.2 W.property.2
      (discriminant23RationalFrobenius P) (discriminant23RationalFrobenius_isArith P)

/-- Pointwise square comparison transfers to every finite Gaussian sum,
with no restriction on the scale and no absolute-value substitution. -/
theorem gaussian_square_signed_le (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (t : ℝ) :
    (∑ p ∈ S, fullHeatCoeff (p^2)*Real.exp (-Real.pi*((p:ℝ)^2*t)^2)) ≤
      ∑ p ∈ S, fullHeatCoeff p*Real.exp (-Real.pi*((p:ℝ)^2*t)^2) := by
  apply Finset.sum_le_sum
  intro p hp
  exact mul_le_mul_of_nonneg_right (fullHeatCoeff_square_le p (hS p hp)) (Real.exp_pos _).le

end
end FieldTarget

#print axioms FieldTarget.fullHeatCoeff_square_adams
#print axioms FieldTarget.fullHeatCoeff_square_le_at_place
#print axioms FieldTarget.fullHeatCoeff_square_le
#print axioms FieldTarget.gaussian_square_signed_le
