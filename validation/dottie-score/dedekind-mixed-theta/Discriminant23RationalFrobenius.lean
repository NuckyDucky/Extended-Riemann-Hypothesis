import S3QuadraticSign
import DedekindDiscriminant23Hilbert
import Mathlib.RingTheory.Ideal.NatInt

/-!
At a rational prime other than 23, the Frobenius order is the lower residue
degree times the order of the ideal class. Its powers fix the quadratic
subfield precisely at multiples of the lower residue degree.
-/

namespace FieldTarget

open IsDedekindDomain ClassFieldTheory
open scoped NumberField Pointwise

theorem ratPrimeAbsNorm_prime (p : HeightOneSpectrum (𝓞 ℚ)) :
    p.asIdeal.absNorm.Prime := by
  let e := Rat.ringOfIntegersEquiv
  let J : Ideal ℤ := p.asIdeal.map (e : 𝓞 ℚ →+* ℤ)
  have hPrime : J.IsPrime := Ideal.map_isPrime_of_surjective e.surjective (by
    rw [(RingHom.injective_iff_ker_eq_bot _).mp e.injective]
    exact bot_le)
  have hNe : J ≠ ⊥ := by
    intro h
    have hBack : J.comap (e : 𝓞 ℚ →+* ℤ) = p.asIdeal :=
      Ideal.comap_map_of_bijective (e : 𝓞 ℚ →+* ℤ) e.bijective
    rw [h, Ideal.comap_bot_of_injective (e : 𝓞 ℚ →+* ℤ) e.injective] at hBack
    exact p.ne_bot hBack.symm
  have hNorm : p.asIdeal.absNorm = J.absNorm := by
    simp only [Ideal.absNorm_apply, Submodule.cardQuot_apply]
    exact Nat.card_congr (Ideal.quotientEquiv p.asIdeal J e rfl).toEquiv
  rw [hNorm]
  exact (Int.prime_absNorm J).mpr (Ideal.prime_of_isPrime hNe hPrime)

private theorem unramifiedAt_of_ratPrimeAbsNorm_not_dvd
    (K : Type*) [Field K] [NumberField K]
    (p : HeightOneSpectrum (𝓞 ℚ)) (P : HeightOneSpectrum (𝓞 K))
    (hP : P.asIdeal.LiesOver p.asIdeal) (hDisc : ¬ (p.asIdeal.absNorm : ℤ) ∣ NumberField.discr K) :
    Algebra.IsUnramifiedAt (𝓞 ℚ) P.asIdeal := by
  let : P.asIdeal.LiesOver p.asIdeal := hP
  have hPrimeInt : Prime (p.asIdeal.absNorm : ℤ) :=
    Nat.prime_iff_prime_int.mp (ratPrimeAbsNorm_prime p)
  have hMem : ((p.asIdeal.absNorm : ℤ) : 𝓞 K) ∈ P.asIdeal := by
    have h := (Ideal.mem_of_liesOver P.asIdeal p.asIdeal
      (p.asIdeal.absNorm : 𝓞 ℚ)).mp (Ideal.absNorm_mem p.asIdeal)
    simpa using h
  have : Algebra.IsUnramifiedAt ℤ P.asIdeal :=
    (NumberField.not_dvd_discr_iff_forall_mem K (𝓞 K) hPrimeInt).mp
      hDisc P.asIdeal P.isPrime hMem
  exact Algebra.IsUnramifiedAt.of_restrictScalars ℤ P.asIdeal

local notation "L" => Discriminant23GaloisField
local notation "F" => (discriminant23QuadraticSubfield : Type)
local notation "G" => (L ≃ₐ[ℚ] L)

/-- A prime of the actual splitting field above any rational prime other than
23 is unramified over the rational field. -/
theorem discriminant23_galois_unramified_at_rat_prime
    (p : HeightOneSpectrum (𝓞 ℚ)) (hp : p.asIdeal.absNorm ≠ 23)
    (P : HeightOneSpectrum (𝓞 L)) (hP : P.asIdeal.LiesOver p.asIdeal) :
    Algebra.IsUnramifiedAt (𝓞 ℚ) P.asIdeal := by
  apply unramifiedAt_of_ratPrimeAbsNorm_not_dvd L p P hP
  intro h
  have hn := Int.natAbs_dvd_natAbs.mpr h
  rw [Int.natAbs_natCast, discriminant23_galois_discriminant_abs] at hn
  exact hp ((Nat.prime_dvd_prime_iff_eq (ratPrimeAbsNorm_prime p) (by decide : Nat.Prime 23)).mp
    ((ratPrimeAbsNorm_prime p).dvd_of_dvd_pow hn))

/-- The embedded quadratic field is unramified at the same rational primes. -/
theorem discriminant23_quadratic_unramified_at_rat_prime
    (p : HeightOneSpectrum (𝓞 ℚ)) (hp : p.asIdeal.absNorm ≠ 23)
    (Q : HeightOneSpectrum (𝓞 F)) (hQ : Q.asIdeal.LiesOver p.asIdeal) :
    Algebra.IsUnramifiedAt (𝓞 ℚ) Q.asIdeal := by
  apply unramifiedAt_of_ratPrimeAbsNorm_not_dvd F p Q hQ
  intro h
  have hn := Int.natAbs_dvd_natAbs.mpr h
  rw [Int.natAbs_natCast, discriminant23_quadratic_discriminant] at hn
  exact hp ((Nat.prime_dvd_prime_iff_eq (ratPrimeAbsNorm_prime p) (by decide : Nat.Prime 23)).mp hn)

/-- At an unramified prime of a finite Galois extension, any arithmetic
Frobenius has order equal to the residue degree. -/
theorem orderOf_isArithFrobAt_eq_inertiaDeg
    {K M : Type*} [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra K M] [IsGalois K M]
    (p : HeightOneSpectrum (𝓞 K)) (P : HeightOneSpectrum (𝓞 M))
    (hP : P.asIdeal.LiesOver p.asIdeal)
    (hUnram : Algebra.IsUnramifiedAt (𝓞 K) P.asIdeal)
    (σ : Gal(M/K)) (hσ : IsArithFrobAt (𝓞 K) σ P.asIdeal) :
    orderOf σ = P.asIdeal.inertiaDeg (𝓞 K) := by
  let : P.asIdeal.LiesOver p.asIdeal := hP
  let : Field ((𝓞 K) ⧸ p.asIdeal) := Ideal.Quotient.field _
  let : Field ((𝓞 M) ⧸ P.asIdeal) := Ideal.Quotient.field _
  let : Finite ((𝓞 K) ⧸ p.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient p.ne_bot
  let : Finite ((𝓞 M) ⧸ P.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient P.ne_bot
  let : Fintype ((𝓞 K) ⧸ p.asIdeal) := Fintype.ofFinite _
  let σP : MulAction.stabilizer Gal(M/K) P.asIdeal := ⟨σ, hσ.mem_stabilizer⟩
  let φ := Ideal.Quotient.stabilizerHom P.asIdeal p.asIdeal Gal(M/K)
  have hImage : φ σP = FiniteField.frobeniusAlgEquivOfAlgebraic
      ((𝓞 K) ⧸ p.asIdeal) ((𝓞 M) ⧸ P.asIdeal) := by
    apply AlgEquiv.ext
    intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk P.asIdeal (σ • a) =
      Ideal.Quotient.mk P.asIdeal a ^ Fintype.card ((𝓞 K) ⧸ p.asIdeal)
    have h := hσ.mk_apply a
    rw [← hP.over, Nat.card_eq_fintype_card] at h
    exact h
  have hTrivial := (unramified_iff_inertia_bot p P hP).mp hUnram
  have hOrder : orderOf σ = orderOf (φ σP) := by
    apply orderOf_eq_orderOf_iff.mpr
    intro n
    rw [← map_pow]
    change _ ↔ σP ^ n ∈ φ.ker
    rw [show φ.ker = _ from Ideal.Quotient.ker_stabilizerHom P.asIdeal p.asIdeal Gal(M/K)]
    have h := Ideal.coe_mem_inertia (I := P.asIdeal) (σ := σP ^ n)
    rw [hTrivial, Subgroup.mem_bot] at h
    exact h
  rw [hOrder, hImage, FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic]
  exact (Ideal.inertiaDeg_eq_of_isMaximal p.asIdeal P.asIdeal).symm

/-- Mathlib's chosen arithmetic Frobenius in the actual degree-six extension. -/
noncomputable def discriminant23RationalFrobenius (P : HeightOneSpectrum (𝓞 L)) : G :=
  arithFrobAt (𝓞 ℚ) G P.asIdeal

theorem discriminant23RationalFrobenius_isArith (P : HeightOneSpectrum (𝓞 L)) :
    IsArithFrobAt (𝓞 ℚ) (discriminant23RationalFrobenius P) P.asIdeal := by
  exact IsArithFrobAt.arithFrobAt (𝓞 ℚ) G P.asIdeal

/-- The chosen Frobenius elements over a rational prime are conjugate. -/
theorem discriminant23RationalFrobenius_isConj
    (p : HeightOneSpectrum (𝓞 ℚ)) (P P' : HeightOneSpectrum (𝓞 L))
    (hP : P.asIdeal.LiesOver p.asIdeal) (hP' : P'.asIdeal.LiesOver p.asIdeal) :
    IsConj (discriminant23RationalFrobenius P) (discriminant23RationalFrobenius P') :=
  isConj_arithFrobAt (𝓞 ℚ) G P.asIdeal P'.asIdeal (hP.over.symm.trans hP'.over)

/-- The Frobenius order in the degree-six extension, expressed using the
actual quadratic ideal class. -/
theorem discriminant23_orderOf_frobenius_eq
    (p : HeightOneSpectrum (𝓞 ℚ)) (hp : p.asIdeal.absNorm ≠ 23)
    (Q : HeightOneSpectrum (𝓞 F)) (P : HeightOneSpectrum (𝓞 L))
    (hQ : Q.asIdeal.LiesOver p.asIdeal) (hP : P.asIdeal.LiesOver Q.asIdeal)
    (σ : G) (hσ : IsArithFrobAt (𝓞 ℚ) σ P.asIdeal) :
    orderOf σ = Q.asIdeal.inertiaDeg (𝓞 ℚ) *
      orderOf (ClassGroup.mk F (finitePrimeFractionalIdeal Q)) := by
  let : Q.asIdeal.LiesOver p.asIdeal := hQ
  let : P.asIdeal.LiesOver Q.asIdeal := hP
  have hOver : P.asIdeal.LiesOver p.asIdeal := Ideal.LiesOver.trans _ Q.asIdeal _
  have hUnram := discriminant23_galois_unramified_at_rat_prime p hp P hOver
  rw [orderOf_isArithFrobAt_eq_inertiaDeg p P hOver hUnram σ hσ,
    Ideal.inertiaDeg_tower (R := 𝓞 ℚ) Q.asIdeal P.asIdeal,
    discriminant23_relative_residue_degree_eq_class_order Q P hP]

/-- Powers of Frobenius fix the actual quadratic field at precisely the
multiples of the lower residue degree. -/
theorem discriminant23_frobenius_pow_fixes_quadratic_iff
    (p : HeightOneSpectrum (𝓞 ℚ)) (hp : p.asIdeal.absNorm ≠ 23)
    (Q : HeightOneSpectrum (𝓞 F)) (P : HeightOneSpectrum (𝓞 L))
    (hQ : Q.asIdeal.LiesOver p.asIdeal) (hP : P.asIdeal.LiesOver Q.asIdeal)
    (σ : G) (hσ : IsArithFrobAt (𝓞 ℚ) σ P.asIdeal) (m : ℕ) :
    σ ^ m ∈ discriminant23QuadraticSubfield.fixingSubgroup ↔
      Q.asIdeal.inertiaDeg (𝓞 ℚ) ∣ m := by
  let : Q.asIdeal.LiesOver p.asIdeal := hQ
  let : P.asIdeal.LiesOver Q.asIdeal := hP
  have hOver : P.asIdeal.LiesOver p.asIdeal := Ideal.LiesOver.trans _ Q.asIdeal _
  exact frobenius_pow_mem_fixingSubgroup_iff discriminant23QuadraticSubfield p Q P hQ hP
    (discriminant23_galois_unramified_at_rat_prime p hp P hOver) σ hσ m

/-- A Frobenius power is even precisely at multiples of the lower residue degree. -/
theorem discriminant23_sign_frobenius_pow_eq_one_iff
    (p : HeightOneSpectrum (𝓞 ℚ)) (hp : p.asIdeal.absNorm ≠ 23)
    (Q : HeightOneSpectrum (𝓞 F)) (P : HeightOneSpectrum (𝓞 L))
    (hQ : Q.asIdeal.LiesOver p.asIdeal) (hP : P.asIdeal.LiesOver Q.asIdeal)
    (σ : G) (hσ : IsArithFrobAt (𝓞 ℚ) σ P.asIdeal) (m : ℕ) :
    discriminant23PermutationSign (σ ^ m) = 1 ↔ Q.asIdeal.inertiaDeg (𝓞 ℚ) ∣ m :=
  (discriminant23_sign_eq_one_iff_fixes_quadratic (σ ^ m)).trans
    (discriminant23_frobenius_pow_fixes_quadratic_iff p hp Q P hQ hP σ hσ m)

open scoped Classical in
/-- The same trace, expressed only in the lower residue degree and class order. -/
theorem discriminant23_frobenius_trace_pow_eq
    (p : HeightOneSpectrum (𝓞 ℚ)) (hp : p.asIdeal.absNorm ≠ 23)
    (Q : HeightOneSpectrum (𝓞 F)) (P : HeightOneSpectrum (𝓞 L))
    (hQ : Q.asIdeal.LiesOver p.asIdeal) (hP : P.asIdeal.LiesOver Q.asIdeal)
    (σ : G) (hσ : IsArithFrobAt (𝓞 ℚ) σ P.asIdeal) (m : ℕ) :
    discriminant23StandardTrace (σ ^ m) =
      (3 : ℤ) * (if Q.asIdeal.inertiaDeg (𝓞 ℚ) *
          orderOf (ClassGroup.mk F (finitePrimeFractionalIdeal Q)) ∣ m then 1 else 0) -
        (if Q.asIdeal.inertiaDeg (𝓞 ℚ) ∣ m then 1 else 0) := by
  rw [discriminant23_standardTrace_eq_indicators]
  have hOrder := discriminant23_orderOf_frobenius_eq p hp Q P hQ hP σ hσ
  have hId : σ ^ m = 1 ↔ Q.asIdeal.inertiaDeg (𝓞 ℚ) *
      orderOf (ClassGroup.mk F (finitePrimeFractionalIdeal Q)) ∣ m := by
    rw [← hOrder, orderOf_dvd_iff_pow_eq_one]
  have hSign := discriminant23_sign_frobenius_pow_eq_one_iff p hp Q P hQ hP σ hσ m
  simp [hId, hSign]

#check @discriminant23_galois_unramified_at_rat_prime
#check @discriminant23_orderOf_frobenius_eq
#check @discriminant23_frobenius_pow_fixes_quadratic_iff
#check @discriminant23_sign_frobenius_pow_eq_one_iff
#check @discriminant23_frobenius_trace_pow_eq
#print axioms discriminant23_galois_unramified_at_rat_prime
#print axioms discriminant23_quadratic_unramified_at_rat_prime
#print axioms orderOf_isArithFrobAt_eq_inertiaDeg
#print axioms discriminant23RationalFrobenius_isArith
#print axioms discriminant23RationalFrobenius_isConj
#print axioms discriminant23_orderOf_frobenius_eq
#print axioms discriminant23_frobenius_pow_fixes_quadratic_iff
#print axioms discriminant23_sign_frobenius_pow_eq_one_iff
#print axioms discriminant23_frobenius_trace_pow_eq

end FieldTarget
