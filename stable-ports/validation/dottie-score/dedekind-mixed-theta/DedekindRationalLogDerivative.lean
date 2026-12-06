import DedekindEulerByRationalPrime
import EulerFactorLogDerivative
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.NumberTheory.LSeries.Dirichlet

/-! The rational coefficients of the Dedekind logarithmic derivative.
The norm regrouping follows the project's discriminant-23 proof.
For the ideal von Mangoldt weights, compare AxiomMath's PrimeError.lean,
revision c578e9b1b80b7d649bde82eb8f0ff02d176ae301, lines 74–160. -/

namespace FieldTarget

open NumberField IsDedekindDomain Finset
open DedekindZetaZeroFree.Odlyzko
open scoped NumberField Classical

noncomputable section

variable (K : Type*) [Field K] [NumberField K]

local notation "PrimeK" => HeightOneSpectrum (𝓞 K)
local notation "ratSpan" => fun (p : ℕ) ↦ Ideal.span ({(p : ℤ)} : Set ℤ)

private theorem span_ne_bot (p : Nat.Primes) : ratSpan p.val ≠ ⊥ := by
  simp [p.property.ne_zero]

/-- The rational prime ideals contributing at a positive rational power. -/
def primesAtExponent (p k : ℕ) : Finset (Ideal (𝓞 K)) :=
  (IsDedekindDomain.primesOverFinset (ratSpan p) (𝓞 K)).filter
    (fun Q ↦ Q.inertiaDeg ℤ ∣ k)

def residueDegreeMass (p k : ℕ) : ℕ :=
  ∑ Q ∈ primesAtExponent K p k, Q.inertiaDeg ℤ

/-- The von Mangoldt coefficients of a number field, grouped by rational norm. -/
def numberFieldMangoldt (n : ℕ) : ℝ :=
  if IsPrimePow n then
    (residueDegreeMass K n.minFac (Nat.log n.minFac n) : ℝ) * Real.log n.minFac
  else 0

theorem numberFieldMangoldt_primePower {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : 0 < k) :
    numberFieldMangoldt K (p ^ k) = (residueDegreeMass K p k : ℝ) * Real.log p := by
  have hpp : IsPrimePow (p ^ k) := (isPrimePow_nat_iff _).mpr ⟨p, k, hp, hk, rfl⟩
  rw [numberFieldMangoldt, ite_eq_left hpp, hp.pow_minFac hk.ne', Nat.log_pow hp.one_lt]

theorem numberFieldMangoldt_off_primePowers {n : ℕ} (hn : ¬ IsPrimePow n) :
    numberFieldMangoldt K n = 0 :=
  ite_eq_right hn

/-- Only degree-one primes contribute at an ordinary rational prime. -/
theorem residueDegreeMass_one (p : ℕ) :
    residueDegreeMass K p 1 =
      ((IsDedekindDomain.primesOverFinset (ratSpan p) (𝓞 K)).filter
        (fun Q ↦ Q.inertiaDeg ℤ = 1)).card := by
  unfold residueDegreeMass
  simp only [primesAtExponent, Nat.dvd_one]
  let S := (IsDedekindDomain.primesOverFinset (ratSpan p) (𝓞 K)).filter
    (fun Q ↦ Q.inertiaDeg ℤ = 1)
  change (∑ Q ∈ S, Q.inertiaDeg ℤ) = S.card
  rw [show (∑ Q ∈ S, Q.inertiaDeg ℤ) = ∑ _Q ∈ S, (1 : ℕ) from
    Finset.sum_congr rfl (fun _ hQ ↦ (mem_filter.mp hQ).2)]
  simp

theorem residueDegreeMass_le_finrank {p : ℕ} (hp : p.Prime) (k : ℕ) :
    residueDegreeMass K p k ≤ Module.finrank ℚ K := by
  let : Fact p.Prime := ⟨hp⟩
  let I := ratSpan p
  let hMaximal : I.IsMaximal := Int.ideal_span_isMaximal_of_prime p
  let : I.IsMaximal := hMaximal
  let : I.IsPrime := hMaximal.isPrime
  have hI : I ≠ ⊥ := span_ne_bot ⟨p, hp⟩
  let S := IsDedekindDomain.primesOverFinset I (𝓞 K)
  have hFinite : Finite (I.primesOver (𝓞 K)) := by
    rw [← IsDedekindDomain.coe_primesOverFinset hI (𝓞 K)]
    exact Finite.of_fintype _
  let : Fintype (I.primesOver (𝓞 K)) := Fintype.ofFinite _
  let e : {Q // Q ∈ S} ≃ I.primesOver (𝓞 K) :=
    Equiv.subtypeEquivRight (fun Q ↦ IsDedekindDomain.mem_primesOverFinset_iff hI (𝓞 K))
  have hSum := Ideal.sum_ramification_inertia_eq_finrank I (𝓞 K)
  rw [RingOfIntegers.rank] at hSum
  calc
    _ ≤ ∑ Q ∈ S, Q.inertiaDeg ℤ := Finset.sum_le_sum_of_subset (filter_subset _ _)
    _ ≤ ∑ Q ∈ S, Q.ramificationIdx ℤ * Q.inertiaDeg ℤ := by
      apply Finset.sum_le_sum
      intro Q hQ
      let : Q.IsPrime := ((IsDedekindDomain.mem_primesOverFinset_iff hI (𝓞 K)).mp hQ).1
      exact Nat.le_mul_of_pos_left _ (Ideal.ramificationIdx_pos (R := ℤ) (q := Q))
    _ = ∑ Q : {Q // Q ∈ S}, Q.val.ramificationIdx ℤ * Q.val.inertiaDeg ℤ :=
      (Finset.sum_coe_sort S _).symm
    _ = ∑ Q : I.primesOver (𝓞 K), Q.val.ramificationIdx ℤ * Q.val.inertiaDeg ℤ :=
      Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
    _ = _ := hSum

private def idealPowerNorm (v : PrimeK × ℕ) : ℕ :=
  v.1.asIdeal.absNorm ^ (v.2 + 1)

private theorem primeIdeal_over (Q : PrimeK) :
    ∃ p : Nat.Primes, Q.asIdeal.LiesOver (ratSpan p.val) := by
  obtain ⟨⟨p, P⟩, hP⟩ := (rationalPrimeFiberEquiv K).surjective Q
  let : Fact p.val.Prime := ⟨p.property⟩
  let : (ratSpan p.val).IsMaximal := Int.ideal_span_isMaximal_of_prime p.val
  have hIdeal := congrArg HeightOneSpectrum.asIdeal hP
  rw [rationalPrimeFiberEquiv_asIdeal] at hIdeal
  rw [← hIdeal]
  exact ⟨p, ((IsDedekindDomain.mem_primesOverFinset_iff (span_ne_bot p) (𝓞 K)).mp P.property).2⟩

private theorem idealPowerNorm_eq {Q : PrimeK} {p : Nat.Primes} (j : ℕ)
    (hOver : Q.asIdeal.LiesOver (ratSpan p.val)) :
    idealPowerNorm K (Q, j) = p.val ^ (Q.asIdeal.inertiaDeg ℤ * (j + 1)) := by
  let : Fact p.val.Prime := ⟨p.property⟩
  let : Q.asIdeal.LiesOver (ratSpan p.val) := hOver
  rw [idealPowerNorm, pow_mul, Ideal.pow_inertiaDeg p.val Q.asIdeal]

private theorem idealPowerNorm_isPrimePower (v : PrimeK × ℕ) :
    IsPrimePow (idealPowerNorm K v) := by
  obtain ⟨Q, j⟩ := v
  obtain ⟨p, hp⟩ := primeIdeal_over K Q
  rw [idealPowerNorm_eq K j hp]
  exact (isPrimePow_nat_iff _).mpr ⟨p.val, _, p.property,
    Nat.mul_pos (Ideal.inertiaDeg_pos Q.asIdeal ℤ) (Nat.succ_pos j), rfl⟩

private theorem idealPowerNorm_iff (Q : PrimeK) (p : Nat.Primes) (j k : ℕ) (hk : 0 < k) :
    idealPowerNorm K (Q, j) = p.val ^ k ↔
      Q.asIdeal.LiesOver (ratSpan p.val) ∧ Q.asIdeal.inertiaDeg ℤ * (j + 1) = k := by
  constructor
  · intro h
    obtain ⟨q, hq⟩ := primeIdeal_over K Q
    rw [idealPowerNorm_eq K j hq] at h
    have hd : 0 < Q.asIdeal.inertiaDeg ℤ := Ideal.inertiaDeg_pos Q.asIdeal ℤ
    have hBase := congrArg Nat.minFac h
    rw [q.property.pow_minFac (mul_ne_zero hd.ne' (Nat.succ_ne_zero _)),
      p.property.pow_minFac hk.ne'] at hBase
    have he : q = p := Subtype.ext hBase
    subst q
    exact ⟨hq, Nat.pow_right_injective p.property.one_lt h⟩
  · rintro ⟨hOver, h⟩
    rw [idealPowerNorm_eq K j hOver, h]

private def idealPowerFiber (p : Nat.Primes) (k : ℕ) (hk : 0 < k) :
    {v : PrimeK × ℕ // idealPowerNorm K v = p.val ^ k} ≃
      {Q : Ideal (𝓞 K) // Q ∈ primesAtExponent K p.val k} := by
  let : Fact p.val.Prime := ⟨p.property⟩
  let : (ratSpan p.val).IsMaximal := Int.ideal_span_isMaximal_of_prime p.val
  let f (v : {v : PrimeK × ℕ // idealPowerNorm K v = p.val ^ k}) :
      {Q : Ideal (𝓞 K) // Q ∈ primesAtExponent K p.val k} := by
    have h := (idealPowerNorm_iff K v.val.1 p v.val.2 k hk).mp v.property
    exact ⟨v.val.1.asIdeal, mem_filter.mpr
      ⟨(IsDedekindDomain.mem_primesOverFinset_iff (span_ne_bot p) (𝓞 K)).mpr
        ⟨v.val.1.isPrime, h.1⟩, ⟨v.val.2 + 1, h.2.symm⟩⟩⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro v w h
    have hI : v.val.1.asIdeal = w.val.1.asIdeal := congrArg Subtype.val h
    have hv := (idealPowerNorm_iff K v.val.1 p v.val.2 k hk).mp v.property
    have hw := (idealPowerNorm_iff K w.val.1 p w.val.2 k hk).mp w.property
    have hStamp := hv.2.trans hw.2.symm
    rw [hI] at hStamp
    exact Subtype.ext (Prod.ext (HeightOneSpectrum.ext hI)
      (Nat.succ.inj ((Nat.mul_left_cancel_iff (Ideal.inertiaDeg_pos w.val.1.asIdeal ℤ)).mp hStamp)))
  · intro Q
    have h := mem_filter.mp Q.property
    have hOver := (IsDedekindDomain.mem_primesOverFinset_iff (span_ne_bot p) (𝓞 K)).mp h.1
    let R : PrimeK := ⟨Q.val, hOver.1, Ideal.ne_bot_of_mem_primesOver (span_ne_bot p) hOver⟩
    let : R.asIdeal.IsPrime := R.isPrime
    let d := R.asIdeal.inertiaDeg ℤ
    have hDvd : d ∣ k := h.2
    have hPos : 0 < k / d := Nat.div_pos (Nat.le_of_dvd hk hDvd) (Ideal.inertiaDeg_pos R.asIdeal ℤ)
    have hNorm := (idealPowerNorm_iff K R p (k / d - 1) k hk).mpr ⟨hOver.2, by
      change d * (k / d - 1 + 1) = k
      rw [Nat.sub_add_cancel hPos, Nat.mul_div_cancel' hDvd]⟩
    exact ⟨⟨(R, k / d - 1), hNorm⟩, Subtype.ext rfl⟩

private def positiveIdealTerm (s : ℂ) (v : PrimeK × ℕ) : ℂ :=
  (Real.log v.1.asIdeal.absNorm : ℂ) * ((v.1.asIdeal.absNorm : ℂ) ^ (-s)) ^ (v.2 + 1)

private theorem positiveIdealTerm_fiber (s : ℂ) (n : ℕ) :
    (∑' v : {v : PrimeK × ℕ // idealPowerNorm K v = n}, positiveIdealTerm K s v.val) =
      LSeries.term (fun m ↦ (numberFieldMangoldt K m : ℂ)) s n := by
  by_cases hn : IsPrimePow n
  · obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff _).mp hn
    let p' : Nat.Primes := ⟨p, hp⟩
    let e := idealPowerFiber K p' k hk
    let c : ℂ := (Real.log p : ℂ) * ((p ^ k : ℕ) : ℂ) ^ (-s)
    let g (Q : Ideal (𝓞 K)) : ℂ := c * (Q.inertiaDeg ℤ : ℂ)
    have hTerm (v : {v : PrimeK × ℕ // idealPowerNorm K v = p ^ k}) :
        positiveIdealTerm K s v.val = g (e v).val := by
      obtain ⟨⟨Q, j⟩, hv⟩ := v
      obtain ⟨hOver, _⟩ := (idealPowerNorm_iff K Q p' j k hk).mp hv
      let : Fact p.Prime := ⟨hp⟩
      let : Q.asIdeal.LiesOver (ratSpan p) := hOver
      have hLog : (Real.log Q.asIdeal.absNorm : ℂ) =
          (Q.asIdeal.inertiaDeg ℤ : ℂ) * (Real.log p : ℂ) := by
        rw [← Ideal.pow_inertiaDeg p Q.asIdeal, Nat.cast_pow, Real.log_pow,
          Complex.ofReal_mul, Complex.ofReal_natCast]
      have hPower : ((Q.asIdeal.absNorm : ℂ) ^ (-s)) ^ (j + 1) =
          ((p ^ k : ℕ) : ℂ) ^ (-s) := by
        rw [← Complex.cpow_nat_mul, Complex.natCast_cpow_natCast_mul, ← Nat.cast_pow]
        exact congrArg (fun a : ℕ ↦ (a : ℂ) ^ (-s)) hv
      change positiveIdealTerm K s (Q, j) = g Q.asIdeal
      simp only [positiveIdealTerm, g, c]
      rw [hLog, hPower]
      ring
    calc
      _ = ∑' v, g (e v).val := tsum_congr hTerm
      _ = ∑' Q : {Q // Q ∈ primesAtExponent K p k}, g Q.val :=
        e.tsum_eq (fun Q : {Q // Q ∈ primesAtExponent K p k} ↦ g Q.val)
      _ = _ := by
        have hCast : (residueDegreeMass K p k : ℂ) =
            ∑ Q ∈ primesAtExponent K p k, (Q.inertiaDeg ℤ : ℂ) := by
          simp only [residueDegreeMass, Nat.cast_sum]
        rw [tsum_fintype, Finset.sum_coe_sort _ g, LSeries.term_of_ne_zero (pow_ne_zero _ hp.ne_zero),
          numberFieldMangoldt_primePower K hp hk, div_eq_mul_inv, ← Complex.cpow_neg,
          Complex.ofReal_mul, Complex.ofReal_natCast, hCast]
        simp only [g, ← Finset.mul_sum, c]
        ring
  · have : IsEmpty {v : PrimeK × ℕ // idealPowerNorm K v = n} :=
      ⟨fun v ↦ hn (v.property ▸ idealPowerNorm_isPrimePower K v.val)⟩
    rw [tsum_empty, LSeries.term_def, numberFieldMangoldt_off_primePowers K hn]
    simp

/-- The absolute-convergence logarithmic derivative of the actual Dedekind
zeta, with each coefficient indexed by a positive rational prime power. -/
theorem dedekindZeta_ne_zero_and_numberFieldMangoldt_hasSum {s : ℂ} (hs : 1 < s.re) :
    NumberField.dedekindZeta K s ≠ 0 ∧
      LSeriesHasSum (fun n ↦ (numberFieldMangoldt K n : ℂ)) s
        (-logDeriv (NumberField.dedekindZeta K) s) := by
  let q (P : PrimeK) := P.asIdeal.absNorm
  have hq (P : PrimeK) : 1 < q P := Nat.one_lt_iff_ne_zero_and_ne_one.mpr
    ⟨Ideal.absNorm_eq_zero_iff.not.mpr P.ne_bot, Ideal.absNorm_eq_one_iff.not.mpr P.isPrime.ne_top⟩
  have hNorm (σ : ℝ) (hσ : 1 < σ) : Summable (fun P : PrimeK ↦ (q P : ℝ) ^ (-σ)) :=
    (summable_ideal_absNorm_rpow K hσ).comp_injective HeightOneSpectrum.asIdeal_injective
  have h := EulerFactorLogDerivative.ne_zero_and_hasSum_logDeriv q (fun _ ↦ 1)
    hq (fun _ ↦ by simp) hNorm (NumberField.dedekindZeta K)
    (fun _ hz ↦ by
      simpa only [EulerFactorLogDerivative.factor, EulerFactorLogDerivative.term, one_mul, q,
        primeIdealFactor, primeIdealNorm, localFactor, inverseNormPower] using
        dedekindZeta_primeIdeal_eulerProduct_hasProd K hz) hs
  refine ⟨h.1, ?_⟩
  have h' : HasSum (positiveIdealTerm K s) (-logDeriv (NumberField.dedekindZeta K) s) :=
    h.2.neg.congr_fun (fun v ↦ by
      simp [positiveIdealTerm, EulerFactorLogDerivative.powerTerm, EulerFactorLogDerivative.term, q])
  exact (h'.tsum_fiberwise (idealPowerNorm K)).congr_fun
    (fun n ↦ (positiveIdealTerm_fiber K s n).symm)

/-- The Dedekind von Mangoldt series in the half-plane of absolute convergence. -/
theorem numberFieldMangoldt_hasSum {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (fun n ↦ (numberFieldMangoldt K n : ℂ)) s
      (-logDeriv (NumberField.dedekindZeta K) s) :=
  (dedekindZeta_ne_zero_and_numberFieldMangoldt_hasSum K hs).2

#print axioms numberFieldMangoldt_primePower
#print axioms residueDegreeMass_one
#print axioms residueDegreeMass_le_finrank
#print axioms dedekindZeta_ne_zero_and_numberFieldMangoldt_hasSum
#print axioms numberFieldMangoldt_hasSum

end

end FieldTarget
