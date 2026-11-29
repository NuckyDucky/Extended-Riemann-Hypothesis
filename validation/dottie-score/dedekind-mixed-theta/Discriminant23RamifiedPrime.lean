import Discriminant23RationalEulerLog
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The ramified rational prime in the discriminant −23 class factors

The prime above 23 in the quadratic subfield is principal with residue degree
one. Both class characters therefore take value one on it, which gives every
coefficient of its rational-prime logarithmic derivative.
-/

namespace FieldTarget

open IsDedekindDomain NumberField
open scoped NumberField BigOperators nonZeroDivisors

noncomputable section

local notation "F23" => (discriminant23QuadraticSubfield : Type)

/-- An integral generator for the prime above 23. -/
def discriminant23RamifiedGenerator : 𝓞 F23 := 2 * discriminant23Omega - 1

theorem discriminant23_ramifiedGenerator_sq :
    discriminant23RamifiedGenerator ^ 2 = (-23 : 𝓞 F23) := by
  unfold discriminant23RamifiedGenerator
  linear_combination 4 * discriminant23Omega_sq

private theorem ramifiedSpan_absNorm :
    (Ideal.span {discriminant23RamifiedGenerator}).absNorm = 23 := by
  have h : Algebra.norm ℤ discriminant23RamifiedGenerator = 23 := by
    convert discriminant23_quadratic_norm (-1) 2 using 1
    · push_cast
      congr 1
      unfold discriminant23RamifiedGenerator
      ring
    · norm_num
  rw [Ideal.absNorm_span_singleton, h]
  rfl

/-- The prime ideal `(2ω − 1)` in the quadratic subfield. -/
def discriminant23RamifiedPrime : HeightOneSpectrum (𝓞 F23) :=
  ⟨Ideal.span {discriminant23RamifiedGenerator}, Ideal.isPrime_of_irreducible_absNorm
    (by rw [ramifiedSpan_absNorm]; exact (Nat.prime_iff.mp (by decide : Nat.Prime 23)).irreducible),
    by
      intro h
      have hn := ramifiedSpan_absNorm
      rw [h, Ideal.absNorm_bot] at hn
      norm_num at hn⟩

theorem discriminant23_ramifiedPrime_asIdeal :
    discriminant23RamifiedPrime.asIdeal = Ideal.span {discriminant23RamifiedGenerator} := rfl

theorem discriminant23_ramifiedPrime_absNorm :
    discriminant23RamifiedPrime.asIdeal.absNorm = 23 :=
  ramifiedSpan_absNorm

private theorem rationalSpan23_absNorm :
    (Ideal.span {(23 : 𝓞 ℚ)}).absNorm = 23 := by
  change (Ideal.span {((23 : ℕ) : 𝓞 ℚ)}).absNorm = 23
  rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, Module.finrank_self, pow_one]

/-- The ideal `(23)` in the rational ring of integers. -/
def discriminant23RationalPrime23 : HeightOneSpectrum (𝓞 ℚ) :=
  ⟨Ideal.span {(23 : 𝓞 ℚ)}, Ideal.isPrime_of_irreducible_absNorm
    (by rw [rationalSpan23_absNorm]; exact (Nat.prime_iff.mp (by decide : Nat.Prime 23)).irreducible),
    by
      intro h
      have hn := rationalSpan23_absNorm
      rw [h, Ideal.absNorm_bot] at hn
      norm_num at hn⟩

theorem discriminant23_rationalPrime23_absNorm :
    discriminant23RationalPrime23.asIdeal.absNorm = 23 :=
  rationalSpan23_absNorm

private theorem ratPrime_asIdeal_eq_span23 (p : HeightOneSpectrum (𝓞 ℚ))
    (hp : p.asIdeal.absNorm = 23) : p.asIdeal = Ideal.span {(23 : 𝓞 ℚ)} := by
  symm
  apply discriminant23RationalPrime23.isMaximal.eq_of_le p.isPrime.ne_top
  change Ideal.span {(23 : 𝓞 ℚ)} ≤ p.asIdeal
  rw [Ideal.span_singleton_le_iff_mem]
  simpa only [hp, Nat.cast_ofNat] using Ideal.absNorm_mem p.asIdeal

/-- The extension of the rational ideal `(23)` is the square of `(2ω − 1)`. -/
theorem discriminant23_map_rationalPrime23 :
    discriminant23RationalPrime23.asIdeal.map (algebraMap (𝓞 ℚ) (𝓞 F23)) =
      discriminant23RamifiedPrime.asIdeal ^ 2 := by
  change (Ideal.span {(23 : 𝓞 ℚ)}).map _ = (Ideal.span {discriminant23RamifiedGenerator}) ^ 2
  rw [Ideal.map_span, Set.image_singleton, map_ofNat, Ideal.span_singleton_pow,
    discriminant23_ramifiedGenerator_sq, Ideal.span_singleton_neg]

theorem discriminant23_ramifiedPrime_liesOver (p : HeightOneSpectrum (𝓞 ℚ))
    (hp : p.asIdeal.absNorm = 23) : discriminant23RamifiedPrime.asIdeal.LiesOver p.asIdeal := by
  refine ⟨p.isMaximal.eq_of_le
    (Ideal.comap_ne_top _ discriminant23RamifiedPrime.isPrime.ne_top) ?_⟩
  rw [ratPrime_asIdeal_eq_span23 p hp, Ideal.span_singleton_le_iff_mem]
  change algebraMap (𝓞 ℚ) (𝓞 F23) (23 : 𝓞 ℚ) ∈ discriminant23RamifiedPrime.asIdeal
  simpa only [map_ofNat, discriminant23_ramifiedPrime_absNorm, Nat.cast_ofNat] using
    Ideal.absNorm_mem discriminant23RamifiedPrime.asIdeal

/-- There is exactly one prime over the rational ideal of norm 23. -/
theorem discriminant23_primesOver_twenty_three (p : HeightOneSpectrum (𝓞 ℚ))
    (hp : p.asIdeal.absNorm = 23) :
    IsDedekindDomain.primesOverFinset p.asIdeal (𝓞 F23) = {discriminant23RamifiedPrime.asIdeal} := by
  classical
  ext q
  rw [IsDedekindDomain.mem_primesOverFinset_iff p.ne_bot, Finset.mem_singleton]
  constructor
  · rintro ⟨hPrime, hOver⟩
    let : q.LiesOver p.asIdeal := hOver
    have h23 : (23 : 𝓞 F23) ∈ q := by
      simpa only [hp, Nat.cast_ofNat, map_ofNat] using
        (Ideal.mem_of_liesOver q p.asIdeal (p.asIdeal.absNorm : 𝓞 ℚ)).mp
          (Ideal.absNorm_mem p.asIdeal)
    have hSq : discriminant23RamifiedGenerator ^ 2 ∈ q := by
      rw [discriminant23_ramifiedGenerator_sq]
      exact q.neg_mem h23
    have hLe : discriminant23RamifiedPrime.asIdeal ≤ q := by
      rw [discriminant23_ramifiedPrime_asIdeal, Ideal.span_singleton_le_iff_mem]
      exact hPrime.mem_of_pow_mem 2 hSq
    exact (discriminant23RamifiedPrime.isMaximal.eq_of_le hPrime.ne_top hLe).symm
  · rintro rfl
    exact ⟨discriminant23RamifiedPrime.isPrime, discriminant23_ramifiedPrime_liesOver p hp⟩

theorem discriminant23_ramifiedPrime_inertiaDeg (p : HeightOneSpectrum (𝓞 ℚ))
    (hp : p.asIdeal.absNorm = 23) : discriminant23RamifiedPrime.asIdeal.inertiaDeg (𝓞 ℚ) = 1 := by
  let : discriminant23RamifiedPrime.asIdeal.LiesOver p.asIdeal :=
    discriminant23_ramifiedPrime_liesOver p hp
  have h := Ideal.absNorm_pow_inertiaDeg p.asIdeal discriminant23RamifiedPrime.asIdeal
  rw [hp, discriminant23_ramifiedPrime_absNorm, ← pow_one 23] at h
  exact Nat.pow_right_injective (by decide : 1 < 23) h

theorem discriminant23_classWeight_at_ramifiedPrime (k : ℕ) :
    discriminant23ClassWeight k discriminant23RamifiedPrime.asIdeal = 1 := by
  classical
  have h := (ClassGroup.mk0_eq_one_iff
    (mem_nonZeroDivisors_of_ne_zero discriminant23RamifiedPrime.ne_bot)).mpr
      (by rw [discriminant23_ramifiedPrime_asIdeal]; infer_instance)
  simp only [discriminant23ClassWeight, dite_eq_left discriminant23RamifiedPrime.ne_bot,
    h, map_one, one_pow]

/-- Each coefficient at the ramified rational prime is one. -/
theorem discriminant23_rationalEulerLogCoeff_at_twenty_three (p : HeightOneSpectrum (𝓞 ℚ))
    (hp : p.asIdeal.absNorm = 23) (n : ℕ) : discriminant23RationalEulerLogCoeff p n = 1 := by
  rw [discriminant23RationalEulerLogCoeff, discriminant23_primesOver_twenty_three p hp,
    Finset.sum_singleton, discriminant23_ramifiedPrime_inertiaDeg p hp]
  norm_num [discriminant23PairedClassLogWeight, discriminant23_classWeight_at_ramifiedPrime]

private theorem norm_twenty_three_cpow_neg_lt_one (w : ℂ) (hw : 0 < w.re) :
    ‖(23 : ℂ) ^ (-w)‖ < 1 := by
  change ‖((23 : ℕ) : ℂ) ^ (-w)‖ < 1
  rw [Complex.norm_natCast_cpow_of_pos (by decide : 0 < (23 : ℕ)), Complex.neg_re]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hw)

/-- The sum of the local logarithmic-derivative coefficients at 23, for `0 < re w`. -/
theorem discriminant23_ramifiedLogDeriv_hasSum (p : HeightOneSpectrum (𝓞 ℚ))
    (hp : p.asIdeal.absNorm = 23) (w : ℂ) (hw : 0 < w.re) :
    HasSum (fun n : ℕ ↦ -(Real.log 23 : ℂ) * discriminant23RationalEulerLogCoeff p (n + 1) *
        ((23 : ℂ) ^ (-w)) ^ (n + 1))
      (-(Real.log 23 : ℂ) * (23 : ℂ) ^ (-w) / (1 - (23 : ℂ) ^ (-w))) := by
  let x := (23 : ℂ) ^ (-w)
  have hx : ‖x‖ < 1 := norm_twenty_three_cpow_neg_lt_one w hw
  simpa only [x, discriminant23_rationalEulerLogCoeff_at_twenty_three p hp, mul_one,
    pow_succ', ← mul_assoc, div_eq_mul_inv] using
      (hasSum_geometric_of_norm_lt_one hx).mul_left (-(Real.log 23 : ℂ) * x)

/-- The local logarithm at 23 has the derivative given by its prime-power series. -/
theorem discriminant23_ramifiedLogDeriv_hasDerivAt (w : ℂ) (hw : 0 < w.re) :
    HasDerivAt (fun z : ℂ ↦ -Complex.log (1 - (23 : ℂ) ^ (-z)))
      (-(Real.log 23 : ℂ) * (23 : ℂ) ^ (-w) / (1 - (23 : ℂ) ^ (-w))) w := by
  let x := (23 : ℂ) ^ (-w)
  have hx : x.re < 1 :=
    (Complex.re_le_norm x).trans_lt (norm_twenty_three_cpow_neg_lt_one w hw)
  have hSlit : 1 - x ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr ∘ Or.inl
    simpa only [Complex.sub_re, Complex.one_re] using sub_pos.mpr hx
  have hPow := (hasDerivAt_id w).neg.const_cpow (c := (23 : ℂ)) (Or.inl (by norm_num))
  have hDeriv := ((Complex.hasDerivAt_log hSlit).comp w (hPow.const_sub 1)).neg
  have hLog : Complex.log (23 : ℂ) = (Real.log 23 : ℂ) := by
    simpa only [Complex.ofReal_ofNat] using (Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 23)).symm
  rw [hLog] at hDeriv
  change HasDerivAt (fun z : ℂ ↦ -Complex.log (1 - (23 : ℂ) ^ (-z)))
    (-((1 - x)⁻¹ * -(x * (Real.log 23 : ℂ) * -1))) w at hDeriv
  change HasDerivAt _ (-(Real.log 23 : ℂ) * x / (1 - x)) w
  convert hDeriv using 1
  rw [div_eq_mul_inv]
  ring

#print axioms discriminant23_ramifiedGenerator_sq
#print axioms discriminant23_ramifiedPrime_absNorm
#print axioms discriminant23_rationalPrime23_absNorm
#print axioms discriminant23_map_rationalPrime23
#print axioms discriminant23_ramifiedPrime_liesOver
#print axioms discriminant23_primesOver_twenty_three
#print axioms discriminant23_ramifiedPrime_inertiaDeg
#print axioms discriminant23_classWeight_at_ramifiedPrime
#print axioms discriminant23_rationalEulerLogCoeff_at_twenty_three
#print axioms discriminant23_ramifiedLogDeriv_hasSum
#print axioms discriminant23_ramifiedLogDeriv_hasDerivAt

end

end FieldTarget
