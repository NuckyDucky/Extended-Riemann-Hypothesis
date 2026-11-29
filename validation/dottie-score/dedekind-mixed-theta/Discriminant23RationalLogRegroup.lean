import Discriminant23PrimePowerRemainder
import Discriminant23RamifiedPrime
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-!
# Rational norm regrouping for the discriminant −23 class factors

The averaged quadratic-ideal prime-power series regroups by absolute norms.
Above a rational prime `p`, a quadratic prime of residue degree `d` contributes
at `p ^ k` precisely when `d ∣ k`, with logarithm `d * log p` and exponent `k / d`.
-/

namespace FieldTarget

open IsDedekindDomain NumberField
open scoped NumberField BigOperators

noncomputable section

local notation "F23" => (discriminant23QuadraticSubfield : Type)
local notation "RatPrime" => HeightOneSpectrum (𝓞 ℚ)
local notation "QuadPrime" => HeightOneSpectrum (𝓞 F23)

private theorem ratSpan_absNorm (p : ℕ) :
    (Ideal.span {(p : 𝓞 ℚ)}).absNorm = p := by
  rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, Module.finrank_self, pow_one]

private theorem ratSpan_isPrime {p : ℕ} (hp : p.Prime) :
    (Ideal.span {(p : 𝓞 ℚ)}).IsPrime := by
  apply Ideal.isPrime_of_irreducible_absNorm
  rw [ratSpan_absNorm]
  exact (Nat.prime_iff.mp hp).irreducible

private theorem ratSpan_ne_bot {p : ℕ} (hp : p.Prime) :
    Ideal.span {(p : 𝓞 ℚ)} ≠ ⊥ := by
  intro h
  have hn := ratSpan_absNorm p
  rw [h, Ideal.absNorm_bot] at hn
  exact hp.ne_zero hn.symm

private theorem exists_ratPrime_absNorm {p : ℕ} (hp : p.Prime) :
    ∃ q : RatPrime, q.asIdeal.absNorm = p :=
  ⟨⟨_, ratSpan_isPrime hp, ratSpan_ne_bot hp⟩, ratSpan_absNorm p⟩

private theorem ratPrime_asIdeal_eq_span_absNorm (p : RatPrime) :
    p.asIdeal = Ideal.span {(p.asIdeal.absNorm : 𝓞 ℚ)} := by
  have hp := ratPrimeAbsNorm_prime p
  exact (((ratSpan_isPrime hp).isMaximal (ratSpan_ne_bot hp)).eq_of_le p.isPrime.ne_top
    (Ideal.span_singleton_absNorm_le p.asIdeal)).symm

/-- The integer that indexes a positive quadratic prime power in the L-series. -/
def discriminant23IdealPrimePowerNorm (v : QuadPrime × ℕ) : ℕ :=
  v.1.asIdeal.absNorm ^ (v.2 + 1)

/-- The integer norm of a quadratic prime power as a power of its base prime norm. -/
theorem discriminant23_idealPrimePowerNorm_eq (q : QuadPrime) (j : ℕ) :
    discriminant23IdealPrimePowerNorm (q, j) =
      (q.under (𝓞 ℚ)).asIdeal.absNorm ^ (q.asIdeal.inertiaDeg (𝓞 ℚ) * (j + 1)) := by
  let : q.asIdeal.LiesOver (q.under (𝓞 ℚ)).asIdeal := ⟨rfl⟩
  rw [discriminant23IdealPrimePowerNorm, pow_mul,
    Ideal.absNorm_pow_inertiaDeg (q.under (𝓞 ℚ)).asIdeal q.asIdeal]

theorem discriminant23_idealPrimePowerNorm_isPrimePow (v : QuadPrime × ℕ) :
    IsPrimePow (discriminant23IdealPrimePowerNorm v) := by
  obtain ⟨q, j⟩ := v
  rw [discriminant23_idealPrimePowerNorm_eq]
  exact (isPrimePow_nat_iff _).mpr ⟨_, _, ratPrimeAbsNorm_prime (q.under (𝓞 ℚ)),
    Nat.mul_pos (Ideal.inertiaDeg_pos q.asIdeal (𝓞 ℚ)) (Nat.succ_pos _), rfl⟩

/-- The exact residue-degree condition for a quadratic prime power to have
norm equal to a fixed positive rational prime power. -/
theorem discriminant23_idealPrimePowerNorm_eq_iff (q : QuadPrime) (p : RatPrime)
    (j k : ℕ) (hk : 0 < k) :
    discriminant23IdealPrimePowerNorm (q, j) = p.asIdeal.absNorm ^ k ↔
      q.asIdeal.LiesOver p.asIdeal ∧ q.asIdeal.inertiaDeg (𝓞 ℚ) * (j + 1) = k := by
  constructor
  · intro h
    let u := q.under (𝓞 ℚ)
    have hu := ratPrimeAbsNorm_prime u
    have hp := ratPrimeAbsNorm_prime p
    have hd := Ideal.inertiaDeg_pos q.asIdeal (𝓞 ℚ)
    rw [discriminant23_idealPrimePowerNorm_eq] at h
    change u.asIdeal.absNorm ^ (q.asIdeal.inertiaDeg (𝓞 ℚ) * (j + 1)) = _ at h
    have hNorm := congrArg Nat.minFac h
    rw [hu.pow_minFac (mul_ne_zero hd.ne' (Nat.succ_ne_zero _)), hp.pow_minFac hk.ne'] at hNorm
    have hBase : u = p := by
      apply HeightOneSpectrum.ext
      rw [ratPrime_asIdeal_eq_span_absNorm u, ratPrime_asIdeal_eq_span_absNorm p, hNorm]
    exact ⟨⟨congrArg HeightOneSpectrum.asIdeal hBase.symm⟩,
      Nat.pow_right_injective hp.one_lt (by rwa [hNorm] at h)⟩
  · rintro ⟨hOver, hExp⟩
    let : q.asIdeal.LiesOver p.asIdeal := hOver
    rw [discriminant23IdealPrimePowerNorm,
      ← Ideal.absNorm_pow_inertiaDeg p.asIdeal q.asIdeal, ← pow_mul, hExp]

/-- The quadratic primes contributing to the rational coefficient at exponent `k`. -/
def discriminant23QuadraticPrimesAtExponent (p : RatPrime) (k : ℕ) : Finset (Ideal (𝓞 F23)) :=
  (IsDedekindDomain.primesOverFinset p.asIdeal (𝓞 F23)).filter
    fun Q ↦ Q.inertiaDeg (𝓞 ℚ) ∣ k

/-- At a fixed positive rational prime power, forgetting the exponent is an
equivalence onto the quadratic primes whose residue degree divides it. -/
def discriminant23_idealPrimePowerFiberEquiv (p : RatPrime) (k : ℕ) (hk : 0 < k) :
    {v : QuadPrime × ℕ // discriminant23IdealPrimePowerNorm v = p.asIdeal.absNorm ^ k} ≃
      {Q : Ideal (𝓞 F23) // Q ∈ discriminant23QuadraticPrimesAtExponent p k} := by
  let f : {v : QuadPrime × ℕ // discriminant23IdealPrimePowerNorm v = p.asIdeal.absNorm ^ k} →
      {Q : Ideal (𝓞 F23) // Q ∈ discriminant23QuadraticPrimesAtExponent p k} := fun x ↦
    ⟨x.1.1.asIdeal, by
      have h := (discriminant23_idealPrimePowerNorm_eq_iff x.1.1 p x.1.2 k hk).mp x.2
      exact Finset.mem_filter.mpr
        ⟨(IsDedekindDomain.mem_primesOverFinset_iff p.ne_bot (𝓞 F23)).mpr
          ⟨x.1.1.isPrime, h.1⟩, ⟨x.1.2 + 1, h.2.symm⟩⟩⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro x y h
    have hIdeal : x.1.1.asIdeal = y.1.1.asIdeal := congrArg Subtype.val h
    have hx := (discriminant23_idealPrimePowerNorm_eq_iff x.1.1 p x.1.2 k hk).mp x.2
    have hy := (discriminant23_idealPrimePowerNorm_eq_iff y.1.1 p y.1.2 k hk).mp y.2
    have hExp := hx.2.trans hy.2.symm
    rw [hIdeal] at hExp
    exact Subtype.ext (Prod.ext (HeightOneSpectrum.ext hIdeal)
      (Nat.succ.inj ((Nat.mul_left_cancel_iff
        (Ideal.inertiaDeg_pos y.1.1.asIdeal (𝓞 ℚ))).mp hExp)))
  · intro Q
    have h := Finset.mem_filter.mp Q.2
    have hOver := (IsDedekindDomain.mem_primesOverFinset_iff p.ne_bot (𝓞 F23)).mp h.1
    let q : QuadPrime := ⟨Q.1, hOver.1, Ideal.ne_bot_of_mem_primesOver p.ne_bot hOver⟩
    let : q.asIdeal.IsPrime := q.isPrime
    let d := q.asIdeal.inertiaDeg (𝓞 ℚ)
    let j := k / d - 1
    have hDvd : d ∣ k := h.2
    have hExp : d * (j + 1) = k := by
      have hPos : 0 < k / d := Nat.div_pos (Nat.le_of_dvd hk hDvd)
        (Ideal.inertiaDeg_pos q.asIdeal (𝓞 ℚ))
      change d * ((k / d - 1) + 1) = k
      rw [Nat.sub_add_cancel hPos, Nat.mul_div_cancel' hDvd]
    have hNorm := (discriminant23_idealPrimePowerNorm_eq_iff q p j k hk).mpr ⟨hOver.2, hExp⟩
    exact ⟨⟨(q, j), hNorm⟩, Subtype.ext rfl⟩

/-- The logarithmic-derivative coefficient supported on positive powers of 23. -/
def discriminant23RamifiedLogDerivCoeff (n : ℕ) : ℂ :=
  if IsPrimePow n ∧ n.minFac = 23 then -(Real.log 23 : ℂ) else 0

/-- The original unramified rational coefficient with the prime powers of 23 restored. -/
def discriminant23FullLogDerivCoeff (n : ℕ) : ℂ :=
  discriminant23UnramifiedLogDerivCoeff n + discriminant23RamifiedLogDerivCoeff n

theorem discriminant23_fullLogDerivCoeff_primePower (p : RatPrime) (k : ℕ) (hk : 0 < k) :
    discriminant23FullLogDerivCoeff (p.asIdeal.absNorm ^ k) =
      -(Real.log p.asIdeal.absNorm : ℂ) * discriminant23RationalEulerLogCoeff p k := by
  have hp := ratPrimeAbsNorm_prime p
  have hPow := (isPrimePow_nat_iff _).mpr ⟨_, _, hp, hk, rfl⟩
  rw [discriminant23FullLogDerivCoeff, discriminant23RamifiedLogDerivCoeff,
    discriminant23UnramifiedLogDerivCoeff, dite_eq_left hPow]
  simp only [hp.pow_minFac hk.ne', Nat.log_pow hp.one_lt, hPow, true_and]
  by_cases h23 : p.asIdeal.absNorm = 23
  · rw [ite_eq_left h23, ite_eq_left h23, zero_add,
      discriminant23_rationalEulerLogCoeff_at_twenty_three p h23, mul_one, h23]
    simp only [Nat.cast_ofNat]
  · simp only [ite_eq_right h23, add_zero]
    apply congrArg (fun q ↦ -(Real.log p.asIdeal.absNorm : ℂ) *
      discriminant23RationalEulerLogCoeff q k)
    apply HeightOneSpectrum.ext
    exact (ratPrime_asIdeal_eq_span_absNorm p).symm

theorem discriminant23_fullLogDerivCoeff_of_not_primePower {n : ℕ} (hn : ¬ IsPrimePow n) :
    discriminant23FullLogDerivCoeff n = 0 := by
  simp [discriminant23FullLogDerivCoeff, discriminant23RamifiedLogDerivCoeff,
    discriminant23UnramifiedLogDerivCoeff, hn]

/-- One term of the averaged pair of positive logarithmic derivatives,
indexed by a quadratic prime and a positive exponent `j + 1`. -/
def discriminant23IdealLogDerivTerm (s : ℂ) (v : QuadPrime × ℕ) : ℂ :=
  -(Real.log v.1.asIdeal.absNorm : ℂ) * discriminant23PairedClassLogWeight v.1.asIdeal (v.2 + 1) *
    ((v.1.asIdeal.absNorm : ℂ) ^ (-s)) ^ (v.2 + 1) / 2

/-- Within each positive rational prime power, the ideal-prime terms are
exactly the contributions in the published rational Euler coefficient. -/
theorem discriminant23_idealLogDeriv_fiber_primePower (s : ℂ) (p : RatPrime) (k : ℕ) (hk : 0 < k) :
    (∑' v : {v : QuadPrime × ℕ // discriminant23IdealPrimePowerNorm v = p.asIdeal.absNorm ^ k},
      discriminant23IdealLogDerivTerm s v.1) =
      -(Real.log p.asIdeal.absNorm : ℂ) * discriminant23RationalEulerLogCoeff p k *
        ((p.asIdeal.absNorm ^ k : ℕ) : ℂ) ^ (-s) := by
  classical
  let e := discriminant23_idealPrimePowerFiberEquiv p k hk
  let g (Q : Ideal (𝓞 F23)) : ℂ := -(Real.log p.asIdeal.absNorm : ℂ) *
    ((p.asIdeal.absNorm ^ k : ℕ) : ℂ) ^ (-s) / 2 *
      ((Q.inertiaDeg (𝓞 ℚ) : ℂ) * discriminant23PairedClassLogWeight Q (k / Q.inertiaDeg (𝓞 ℚ)))
  have hTerm (v : {v : QuadPrime × ℕ //
      discriminant23IdealPrimePowerNorm v = p.asIdeal.absNorm ^ k}) :
      discriminant23IdealLogDerivTerm s v.1 = g (e v).1 := by
    obtain ⟨⟨q, j⟩, hIndex⟩ := v
    change discriminant23IdealLogDerivTerm s (q, j) = g q.asIdeal
    obtain ⟨hOver, hExp⟩ := (discriminant23_idealPrimePowerNorm_eq_iff q p j k hk).mp hIndex
    let : q.asIdeal.LiesOver p.asIdeal := hOver
    have hNorm := Ideal.absNorm_pow_inertiaDeg p.asIdeal q.asIdeal
    have hLog : (Real.log q.asIdeal.absNorm : ℂ) =
        (q.asIdeal.inertiaDeg (𝓞 ℚ) : ℂ) * (Real.log p.asIdeal.absNorm : ℂ) := by
      rw [← hNorm, Nat.cast_pow, Real.log_pow, Complex.ofReal_mul, Complex.ofReal_natCast]
    have hJ : k / q.asIdeal.inertiaDeg (𝓞 ℚ) = j + 1 := by
      rw [← hExp, Nat.mul_div_cancel_left _ (Ideal.inertiaDeg_pos q.asIdeal (𝓞 ℚ))]
    have hPower : ((q.asIdeal.absNorm : ℂ) ^ (-s)) ^ (j + 1) =
        ((p.asIdeal.absNorm ^ k : ℕ) : ℂ) ^ (-s) := by
      rw [← Complex.cpow_nat_mul, Complex.natCast_cpow_natCast_mul, ← Nat.cast_pow]
      exact congrArg (fun n : ℕ ↦ (n : ℂ) ^ (-s)) hIndex
    simp only [discriminant23IdealLogDerivTerm, g]
    rw [hLog, hJ, hPower]
    ring
  calc
    _ = ∑' v, g (e v).1 := tsum_congr hTerm
    _ = ∑' Q : {Q : Ideal (𝓞 F23) // Q ∈ discriminant23QuadraticPrimesAtExponent p k},
          g Q.1 := e.tsum_eq
      (fun Q : {Q : Ideal (𝓞 F23) // Q ∈ discriminant23QuadraticPrimesAtExponent p k} ↦ g Q.1)
    _ = _ := by
      rw [tsum_fintype, Finset.sum_coe_sort _ g]
      simp only [g, ← Finset.mul_sum]
      rw [discriminant23QuadraticPrimesAtExponent, Finset.sum_filter,
        discriminant23RationalEulerLogCoeff]
      ring

/-- Every integer fiber of the ideal sum equals the term of the rational L-series. -/
theorem discriminant23_idealLogDeriv_fiber (s : ℂ) (n : ℕ) :
    (∑' v : {v : QuadPrime × ℕ // discriminant23IdealPrimePowerNorm v = n},
      discriminant23IdealLogDerivTerm s v.1) = LSeries.term discriminant23FullLogDerivCoeff s n := by
  by_cases hn : IsPrimePow n
  · obtain ⟨r, k, hr, hk, rfl⟩ := (isPrimePow_nat_iff _).mp hn
    obtain ⟨p, hp⟩ := exists_ratPrime_absNorm hr
    rw [← hp, LSeries.term_of_ne_zero (pow_ne_zero _ (ratPrimeAbsNorm_prime p).ne_zero),
      discriminant23_fullLogDerivCoeff_primePower p k hk, div_eq_mul_inv, ← Complex.cpow_neg]
    exact discriminant23_idealLogDeriv_fiber_primePower s p k hk
  · have : IsEmpty {v : QuadPrime × ℕ // discriminant23IdealPrimePowerNorm v = n} :=
      ⟨fun v ↦ hn (v.2 ▸ discriminant23_idealPrimePowerNorm_isPrimePow v.1)⟩
    rw [tsum_empty, LSeries.term_def, discriminant23_fullLogDerivCoeff_of_not_primePower hn,
      zero_div, ite_self]

/-- Regrouping any convergent ideal-prime logarithmic-derivative series by
integer norms gives the full rational L-series, including the prime 23. -/
theorem discriminant23_idealLogDeriv_hasSum_rational {s v : ℂ}
    (h : HasSum (discriminant23IdealLogDerivTerm s) v) :
    LSeriesHasSum discriminant23FullLogDerivCoeff s v := by
  exact (h.tsum_fiberwise discriminant23IdealPrimePowerNorm).congr_fun
    fun n ↦ (discriminant23_idealLogDeriv_fiber s n).symm

/-- The closed local logarithmic derivative at the rational prime 23. -/
def discriminant23RamifiedLogDeriv (s : ℂ) : ℂ :=
  -(Real.log 23 : ℂ) * (23 : ℂ) ^ (-s) / (1 - (23 : ℂ) ^ (-s))

/-- The ramified rational L-series sums to its closed local factor. -/
theorem discriminant23_ramifiedLogDeriv_hasLSeriesSum {s : ℂ} (hs : 0 < s.re) :
    LSeriesHasSum discriminant23RamifiedLogDerivCoeff s (discriminant23RamifiedLogDeriv s) := by
  let f (j : ℕ) := (23 : ℕ) ^ (j + 1)
  have hf : Function.Injective f := fun _ _ h ↦
    Nat.succ.inj (Nat.pow_right_injective (by decide : 1 < 23) h)
  have hSupport : Function.support (LSeries.term discriminant23RamifiedLogDerivCoeff s) ⊆
      Set.range f := by
    intro n hn
    by_contra hOutside
    have hOff : ¬ (IsPrimePow n ∧ n.minFac = 23) := by
      rintro ⟨hPow, hMinFac⟩
      obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp hPow
      rw [hp.pow_minFac hk.ne'] at hMinFac
      subst p
      exact hOutside ⟨k - 1, by simp only [f, Nat.sub_add_cancel hk]⟩
    exact hn (by simp only [LSeries.term_def, discriminant23RamifiedLogDerivCoeff,
      ite_eq_right hOff, zero_div, ite_self])
  apply (hasSum_subtype_iff_of_support_subset hSupport).mp
  apply hf.hasSum_range_iff.mpr
  have hGen := discriminant23_ramifiedLogDeriv_hasSum discriminant23RationalPrime23
    discriminant23_rationalPrime23_absNorm s hs
  refine hGen.congr_fun ?_
  intro j
  have hp : Nat.Prime 23 := by decide
  have hPow : IsPrimePow (f j) ∧ (f j).minFac = 23 :=
    ⟨(isPrimePow_nat_iff (f j)).mpr ⟨23, j + 1, hp, Nat.succ_pos j, rfl⟩,
      hp.pow_minFac (Nat.succ_ne_zero j)⟩
  change LSeries.term discriminant23RamifiedLogDerivCoeff s (f j) = _
  rw [LSeries.term_of_ne_zero (pow_ne_zero _ hp.ne_zero), discriminant23RamifiedLogDerivCoeff,
    ite_eq_left hPow, discriminant23_rationalEulerLogCoeff_at_twenty_three
      discriminant23RationalPrime23 discriminant23_rationalPrime23_absNorm,
    mul_one, div_eq_mul_inv, ← Complex.cpow_neg]
  congr 1
  change (((23 : ℕ) ^ (j + 1) : ℕ) : ℂ) ^ (-s) = (((23 : ℕ) : ℂ) ^ (-s)) ^ (j + 1)
  rw [← Complex.cpow_nat_mul, Complex.natCast_cpow_natCast_mul, Nat.cast_pow]

/-- The ramified local correction is holomorphic on the open right half-plane. -/
theorem discriminant23_ramifiedLogDeriv_analytic :
    AnalyticOnNhd ℂ discriminant23RamifiedLogDeriv {s : ℂ | 0 < s.re} := by
  have hOpen : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hLog : DifferentiableOn ℂ (fun s : ℂ ↦ -Complex.log (1 - (23 : ℂ) ^ (-s)))
      {s : ℂ | 0 < s.re} := fun s hs ↦
    (discriminant23_ramifiedLogDeriv_hasDerivAt s hs).differentiableAt.differentiableWithinAt
  exact AnalyticOnNhd.congr hOpen (hLog.analyticOnNhd hOpen).deriv fun s hs ↦
    (discriminant23_ramifiedLogDeriv_hasDerivAt s hs).deriv

/-- Subtracting the ramified term from the full rational series leaves the published
unramified series. -/
theorem discriminant23_unramified_hasSum_sub_ramified {s v : ℂ} (hs : 0 < s.re)
    (hv : LSeriesHasSum discriminant23FullLogDerivCoeff s v) :
    LSeriesHasSum discriminant23UnramifiedLogDerivCoeff s (v - discriminant23RamifiedLogDeriv s) := by
  have hCoeff : discriminant23FullLogDerivCoeff - discriminant23RamifiedLogDerivCoeff =
      discriminant23UnramifiedLogDerivCoeff := by
    funext n
    simp [discriminant23FullLogDerivCoeff]
  simpa only [hCoeff] using hv.sub (discriminant23_ramifiedLogDeriv_hasLSeriesSum hs)

/-- Subtracting the ramified and higher unramified prime powers leaves the
prime-only series of the original unramified logarithmic derivative. -/
theorem discriminant23_unramifiedPrime_hasSum_sub_corrections {s v : ℂ} (hs : 1 / 2 < s.re)
    (hv : LSeriesHasSum discriminant23FullLogDerivCoeff s v) :
    LSeriesHasSum (RationalPrimePowers.primeCoefficients discriminant23UnramifiedLogDerivCoeff) s
      (v - discriminant23RamifiedLogDeriv s -
        RationalPrimePowers.correction discriminant23UnramifiedLogDerivCoeff s) :=
  discriminant23_unramifiedPrime_hasSum_sub_correction hs
    (discriminant23_unramified_hasSum_sub_ramified (by linarith) hv)

/-- Every regrouped class coefficient is real, including the ramified one. -/
theorem discriminant23_rationalEulerLogCoeff_im (p : RatPrime) (n : ℕ) :
    (discriminant23RationalEulerLogCoeff p n).im = 0 := by
  by_cases h23 : p.asIdeal.absNorm = 23
  · rw [discriminant23_rationalEulerLogCoeff_at_twenty_three p h23 n, Complex.one_im]
  · obtain ⟨Q⟩ := (inferInstance : Nonempty (p.asIdeal.primesOver (𝓞 F23)))
    let q : QuadPrime := ⟨Q.val, Q.property.1, Ideal.ne_bot_of_mem_primesOver p.ne_bot Q.property⟩
    obtain ⟨W⟩ := (inferInstance : Nonempty (q.asIdeal.primesOver (𝓞 Discriminant23GaloisField)))
    let P : HeightOneSpectrum (𝓞 Discriminant23GaloisField) :=
      ⟨W.val, W.property.1, Ideal.ne_bot_of_mem_primesOver q.ne_bot W.property⟩
    rw [discriminant23_rationalEulerLogCoeff_eq_trace p h23 q P Q.property.2 W.property.2
      (discriminant23RationalFrobenius P) (discriminant23RationalFrobenius_isArith P) n]
    exact Complex.intCast_im _

private theorem ramifiedCoeff_im (n : ℕ) : (discriminant23RamifiedLogDerivCoeff n).im = 0 := by
  unfold discriminant23RamifiedLogDerivCoeff
  split_ifs
  · rw [Complex.neg_im, Complex.ofReal_im, neg_zero]
  · exact Complex.zero_im

theorem discriminant23_unramifiedLogDerivCoeff_im (n : ℕ) :
    (discriminant23UnramifiedLogDerivCoeff n).im = 0 := by
  by_cases hn : IsPrimePow n
  · obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff _).mp hn
    obtain ⟨q, hq⟩ := exists_ratPrime_absNorm hp
    have h := congrArg Complex.im (discriminant23_fullLogDerivCoeff_primePower q k hk)
    simp only [discriminant23FullLogDerivCoeff, Complex.add_im, ramifiedCoeff_im, add_zero,
      Complex.mul_im, discriminant23_rationalEulerLogCoeff_im, Complex.neg_im, Complex.ofReal_im,
      neg_zero, mul_zero, zero_mul, hq] at h
    exact h
  · simp [discriminant23UnramifiedLogDerivCoeff, hn]

theorem discriminant23_unramifiedPrimeCoefficients_im (n : ℕ) :
    (RationalPrimePowers.primeCoefficients discriminant23UnramifiedLogDerivCoeff n).im = 0 := by
  simp only [RationalPrimePowers.primeCoefficients, Set.indicator_apply, Set.mem_ofPred_eq]
  split_ifs <;> simp [discriminant23_unramifiedLogDerivCoeff_im]

/-- The prime-only L-series takes real values on the real axis. -/
theorem discriminant23_unramifiedPrimeLSeries_im (t : ℝ) :
    (LSeries (RationalPrimePowers.primeCoefficients discriminant23UnramifiedLogDerivCoeff)
      (t : ℂ)).im = 0 := by
  let b := RationalPrimePowers.primeCoefficients discriminant23UnramifiedLogDerivCoeff
  have hTerm (n : ℕ) : (LSeries.term b (t : ℂ) n).im = 0 := by
    by_cases hn : n = 0
    · rw [hn, LSeries.term_zero, Complex.zero_im]
    · have hCoeff : ((b n).re : ℂ) = b n := Complex.ext (Complex.ofReal_re _) (by
        rw [Complex.ofReal_im, discriminant23_unramifiedPrimeCoefficients_im n])
      have hBase : (((n : ℝ) ^ t : ℝ) : ℂ) = (n : ℂ) ^ (t : ℂ) := by
        simpa only [Complex.ofReal_natCast] using
          (Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ n) t)
      rw [LSeries.term_of_ne_zero hn, ← hCoeff, ← hBase, ← Complex.ofReal_div, Complex.ofReal_im]
  have hReal (n : ℕ) : LSeries.term b (t : ℂ) n = ((LSeries.term b (t : ℂ) n).re : ℂ) :=
    (Complex.ext (Complex.ofReal_re _) (by rw [Complex.ofReal_im, hTerm n])).symm
  change (∑' n, LSeries.term b (t : ℂ) n).im = 0
  rw [tsum_congr hReal, ← Complex.ofReal_tsum, Complex.ofReal_im]

#print axioms discriminant23_idealPrimePowerNorm_eq
#print axioms discriminant23_idealPrimePowerNorm_isPrimePow
#print axioms discriminant23_idealPrimePowerNorm_eq_iff
#print axioms discriminant23_idealPrimePowerFiberEquiv
#print axioms discriminant23_fullLogDerivCoeff_primePower
#print axioms discriminant23_fullLogDerivCoeff_of_not_primePower
#print axioms discriminant23_idealLogDeriv_fiber_primePower
#print axioms discriminant23_idealLogDeriv_fiber
#print axioms discriminant23_idealLogDeriv_hasSum_rational
#print axioms discriminant23_ramifiedLogDeriv_hasLSeriesSum
#print axioms discriminant23_ramifiedLogDeriv_analytic
#print axioms discriminant23_unramified_hasSum_sub_ramified
#print axioms discriminant23_unramifiedPrime_hasSum_sub_corrections
#print axioms discriminant23_rationalEulerLogCoeff_im
#print axioms discriminant23_unramifiedLogDerivCoeff_im
#print axioms discriminant23_unramifiedPrimeCoefficients_im
#print axioms discriminant23_unramifiedPrimeLSeries_im

end

end FieldTarget
