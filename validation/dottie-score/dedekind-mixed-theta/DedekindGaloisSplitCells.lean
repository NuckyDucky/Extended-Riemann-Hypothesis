import DedekindPrimeAreaFinite
import DedekindCyclicZetaDescent
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.RamificationInertia.Galois

/-! Write the Dedekind prime-window criterion on Galois fields using their
completely split rational primes. The local coefficient calculation uses
only the common residue degree and the ramification-inertia formula. -/

namespace FieldTarget

open ArtinPrimitiveRootsConjecture DyadicPrimeWindow Finset NumberField
open scoped Classical NumberField

noncomputable section

local notation "ratSpan" => fun (p : ℕ) ↦ Ideal.span ({(p : ℤ)} : Set ℤ)

variable (K : Type*) [Field K] [NumberField K]

/-- Complete splitting of a rational prime, expressed as the number of
prime ideals above it. -/
def rationalPrimeSplitsCompletely (p : ℕ) : Prop :=
  ((ratSpan p).primesOver (𝓞 K)).ncard = Module.finrank ℚ K

variable [IsGalois ℚ K]

local instance : MulSemiringAction Gal(K/ℚ) (𝓞 K) :=
  IsIntegralClosure.MulSemiringAction ℤ ℚ K (𝓞 K)

local instance : IsGaloisGroup Gal(K/ℚ) ℤ (𝓞 K) :=
  IsGaloisGroup.of_isFractionRing Gal(K/ℚ) ℤ (𝓞 K) ℚ K

/-- At any rational prime, all prime ideals have the common residue degree.
They contribute together exactly when that degree divides the exponent. -/
theorem residueDegreeMass_of_galois_prime {p : ℕ} (hp : p.Prime) (k : ℕ) :
    residueDegreeMass K p k =
      if (ratSpan p).inertiaDegIn (𝓞 K) ∣ k then
        ((ratSpan p).primesOver (𝓞 K)).ncard * (ratSpan p).inertiaDegIn (𝓞 K)
      else 0 := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let I := ratSpan p
  let : I.IsMaximal := Int.ideal_span_isMaximal_of_prime p
  have hI : I ≠ ⊥ := by simp [I, hp.ne_zero]
  let S := IsDedekindDomain.primesOverFinset I (𝓞 K)
  let f := I.inertiaDegIn (𝓞 K)
  have hSame (Q : Ideal (𝓞 K)) (hQ : Q ∈ S) : Q.inertiaDeg ℤ = f := by
    obtain ⟨hPrime, hOver⟩ := (IsDedekindDomain.mem_primesOverFinset_iff hI (𝓞 K)).mp hQ
    let : Q.IsPrime := hPrime
    let : Q.LiesOver I := hOver
    exact (Ideal.inertiaDegIn_eq_inertiaDeg I Q Gal(K/ℚ)).symm
  have hCount : S.card = (I.primesOver (𝓞 K)).ncard := by
    rw [← IsDedekindDomain.coe_primesOverFinset hI (𝓞 K), Set.ncard_coe_finset]
  calc
    residueDegreeMass K p k = ∑ Q ∈ S, if Q.inertiaDeg ℤ ∣ k then Q.inertiaDeg ℤ else 0 := by
      unfold residueDegreeMass primesAtExponent
      rw [Finset.sum_filter]
    _ = ∑ _Q ∈ S, if f ∣ k then f else 0 :=
      Finset.sum_congr rfl fun Q hQ ↦ by rw [hSame Q hQ]
    _ = _ := by
      change (∑ _Q ∈ S, if f ∣ k then f else 0) = if f ∣ k then
        (I.primesOver (𝓞 K)).ncard * f else 0
      rw [Finset.sum_const, nsmul_eq_mul, hCount]
      split_ifs <;> simp

private theorem galois_unramified_prime_count {p : ℕ} (hp : p.Prime)
    (hdisc : ¬ (p : ℤ) ∣ discr K) :
    ((ratSpan p).primesOver (𝓞 K)).ncard * (ratSpan p).inertiaDegIn (𝓞 K) =
      Module.finrank ℚ K := by
  let : Fact p.Prime := ⟨hp⟩
  let I := ratSpan p
  let : I.IsMaximal := Int.ideal_span_isMaximal_of_prime p
  let : I.IsPrime := Ideal.IsMaximal.isPrime inferInstance
  have hUnr := (NumberField.not_dvd_discr_iff_forall_liesOver K (𝓞 K)
    (Nat.prime_iff_prime_int.mp hp)).mp hdisc
  obtain ⟨Q⟩ := Ideal.nonempty_primesOver (R := ℤ) (S := 𝓞 K) I
  let : Q.val.IsPrime := Q.property.1
  let : Q.val.LiesOver I := Q.property.2
  have hI : I ≠ ⊥ := by simp [I, hp.ne_zero]
  have hQ : Q.val ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hI Q.val
  let : Algebra.IsUnramifiedAt ℤ Q.val := hUnr Q.val (Q.property.1.isMaximal hQ) Q.property.2
  have he : I.ramificationIdxIn (𝓞 K) = 1 :=
    (Ideal.ramificationIdxIn_eq_ramificationIdx I Q.val Gal(K/ℚ)).trans
      (Ideal.ramificationIdx_eq_one Q.val ℤ)
  have h := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn I (𝓞 K) Gal(K/ℚ)
  rw [he, one_mul, IsGalois.card_aut_eq_finrank] at h
  exact h

/-- Away from the discriminant, the contribution at a contributing prime
power is the whole field degree. -/
theorem residueDegreeMass_of_unramified_galois_prime {p : ℕ} (hp : p.Prime)
    (hdisc : ¬ (p : ℤ) ∣ discr K) (k : ℕ) :
    residueDegreeMass K p k =
      if (ratSpan p).inertiaDegIn (𝓞 K) ∣ k then Module.finrank ℚ K else 0 := by
  rw [residueDegreeMass_of_galois_prime K hp, galois_unramified_prime_count K hp hdisc]

theorem numberFieldMangoldt_primePower_of_unramified_galois {p k : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hdisc : ¬ (p : ℤ) ∣ discr K) :
    numberFieldMangoldt K (p ^ k) =
      if (ratSpan p).inertiaDegIn (𝓞 K) ∣ k then
        (Module.finrank ℚ K : ℝ) * Real.log p else 0 := by
  rw [numberFieldMangoldt_primePower K hp hk, residueDegreeMass_of_unramified_galois_prime K hp hdisc]
  split_ifs <;> simp

/-- At exponent one, the nonzero coefficient selects exactly the completely
split primes outside the discriminant. -/
theorem residueDegreeMass_one_eq_splitDegree {p : ℕ} (hp : p.Prime)
    (hdisc : ¬ (p : ℤ) ∣ discr K) :
    residueDegreeMass K p 1 =
      if rationalPrimeSplitsCompletely K p then Module.finrank ℚ K else 0 := by
  classical
  let I := ratSpan p
  let f := I.inertiaDegIn (𝓞 K)
  let g := (I.primesOver (𝓞 K)).ncard
  have hCount : g * f = Module.finrank ℚ K := galois_unramified_prime_count K hp hdisc
  have hSplit : f = 1 ↔ rationalPrimeSplitsCompletely K p := by
    change f = 1 ↔ g = Module.finrank ℚ K
    constructor
    · intro hf
      rwa [hf, mul_one] at hCount
    · intro hg
      have hPos : 0 < Module.finrank ℚ K := Module.finrank_pos
      apply Nat.eq_of_mul_eq_mul_left hPos
      simpa only [hg, mul_one] using hCount
  rw [residueDegreeMass_of_unramified_galois_prime K hp hdisc]
  change (if f ∣ 1 then Module.finrank ℚ K else 0) =
    if rationalPrimeSplitsCompletely K p then Module.finrank ℚ K else 0
  by_cases h : rationalPrimeSplitsCompletely K p
  · rw [ite_eq_left h, ite_eq_left (Nat.dvd_one.mpr (hSplit.mpr h))]
  · rw [ite_eq_right h, ite_eq_right (fun hd ↦ h (hSplit.mp (Nat.dvd_one.mp hd)))]

/-- The cell score formed from the log mass of all primes and the log mass
of the completely split primes multiplied by the field degree. -/
def splitPrimeCellScore (m : ℕ) : ℝ :=
  ∑ p ∈ (cellIndices m).filter Nat.Prime, Real.log p
  - (Module.finrank ℚ K : ℝ) *
      ∑ p ∈ ((cellIndices m).filter Nat.Prime).filter (rationalPrimeSplitsCompletely K), Real.log p

/-- In each cell past twice the absolute discriminant, the prime-ideal
score equals the complete-splitting score. -/
theorem dedekindPrimeCellSum_eq_splitPrimeCellScore {m : ℕ}
    (hm : 2 * (discr K).natAbs ≤ m) :
    (∑ p ∈ cellIndices m, dedekindPrimeScore K p) = splitPrimeCellScore K m := by
  classical
  rw [dedekindPrimeCellSum_eq_productScore, productCellScore_eq_sum, splitPrimeCellScore,
    Finset.sum_filter (s := (cellIndices m).filter Nat.Prime) (rationalPrimeSplitsCompletely K),
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨hpCell, hpPrime⟩ := Finset.mem_filter.mp hp
  have hLo : m < 2 * p := (Finset.mem_filter.mp hpCell).2
  have hpLarge : (discr K).natAbs < p := by omega
  have hdisc : ¬ (p : ℤ) ∣ discr K := by
    intro hd
    have hdNat : p ∣ (discr K).natAbs := by
      simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hd
    have hpos : 0 < (discr K).natAbs := Int.natAbs_pos.mpr (NumberField.discr_ne_zero K)
    exact hpLarge.not_ge (Nat.le_of_dvd hpos hdNat)
  rw [residueDegreeMass_one_eq_splitDegree K hpPrime hdisc]
  split_ifs <;> simp [sub_mul]

theorem cofinalDedekindPositiveArea_iff_splitPrimeCells :
    DedekindCofinalPositiveArea K ↔ CofinalPositiveCellArea (splitPrimeCellScore K) := by
  refine (cofinalDedekindPositiveArea_iff_productCells K).trans
    (cofinalPositiveCellArea_congr (M := 2 * (discr K).natAbs) ?_)
  intro m hm
  rw [← dedekindPrimeCellSum_eq_productScore K, dedekindPrimeCellSum_eq_splitPrimeCellScore K hm]

omit [IsGalois ℚ K] in
/-- The all-field conclusion follows from ordinary RH and cofinal
complete-splitting area bounds on rational Galois fields. -/
theorem dedekindZetaRH_of_galois_splitPrimeAreas
    (hRH : RiemannHypothesis)
    (hArea : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      CofinalPositiveCellArea (splitPrimeCellScore L)) : DedekindZetaRH K :=
  dedekindZetaRH_of_all_galois_over_rat
    (fun L _ _ _ ↦ dedekindZetaRH_of_cofinal_positive_area L hRH
      ((cofinalDedekindPositiveArea_iff_splitPrimeCells L).mpr (hArea L))) K

#print axioms residueDegreeMass_of_galois_prime
#print axioms residueDegreeMass_of_unramified_galois_prime
#print axioms numberFieldMangoldt_primePower_of_unramified_galois
#print axioms residueDegreeMass_one_eq_splitDegree
#print axioms dedekindPrimeCellSum_eq_splitPrimeCellScore
#print axioms cofinalDedekindPositiveArea_iff_splitPrimeCells
#print axioms dedekindZetaRH_of_galois_splitPrimeAreas

end
end FieldTarget
