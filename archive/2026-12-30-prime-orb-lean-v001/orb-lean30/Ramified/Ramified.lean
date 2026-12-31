import DedekindGaloisSplitCells
import Discriminant23RamifiedPrime
import Discriminant23CubicRootTrace
import DedekindRationalLogDerivative
import OrbSextic

/-! Masses over the integer ideal (23). The sextic argument adapts the
checked IdentityField.lean:125–196 from work/lean-night/proofs.
The quadratic calculation works directly over ℤ, avoiding a base change
from the earlier calculation over the integers of ℚ. -/
noncomputable section
namespace PrimeOrb.Continuous
open FieldTarget SuperZetaResearch.Discriminant23SplitMass IsDedekindDomain
open NumberField Finset
open scoped NumberField Classical
local notation "F23" => (discriminant23QuadraticSubfield : Type)
local notation "W" => Discriminant23GaloisField
local notation "v23" => discriminant23RamifiedPrime
local notation "I23" => (Ideal.span {((23 : ℕ) : ℤ)})
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000

private theorem over_23 : (v23).asIdeal.LiesOver I23 := by
  let : Fact (Nat.Prime 23) := ⟨by decide⟩
  let : (I23).IsMaximal := Int.ideal_span_isMaximal_of_prime 23
  refine ⟨Ideal.IsMaximal.eq_of_le (inferInstance : (I23).IsMaximal)
    (Ideal.comap_ne_top _ (v23).isPrime.ne_top) ?_⟩
  rw [Ideal.span_singleton_le_iff_mem]
  change algebraMap ℤ (𝓞 F23) (23 : ℤ) ∈ (v23).asIdeal
  simpa only [map_ofNat, discriminant23_ramifiedPrime_absNorm, Nat.cast_ofNat] using
    Ideal.absNorm_mem (v23).asIdeal

private theorem lower_primes_23 : primesOverFinset I23 (𝓞 F23) = {(v23).asIdeal} := by
  let : Fact (Nat.Prime 23) := ⟨by decide⟩
  let : (I23).IsMaximal := Int.ideal_span_isMaximal_of_prime 23
  have hI : I23 ≠ ⊥ := by simp
  ext q
  rw [mem_primesOverFinset_iff hI, Finset.mem_singleton]
  constructor
  · rintro ⟨hq,ho⟩
    let : q.LiesOver I23 := ho
    have h23 : (23 : 𝓞 F23) ∈ q := by
      simpa only [map_ofNat] using (Ideal.mem_of_liesOver q I23 (23:ℤ)).mp
        (by exact Ideal.subset_span (Set.mem_singleton _))
    apply Eq.symm
    apply (v23).isMaximal.eq_of_le hq.ne_top
    rw [discriminant23_ramifiedPrime_asIdeal, Ideal.span_singleton_le_iff_mem]
    apply hq.mem_of_pow_mem 2
    rw [discriminant23_ramifiedGenerator_sq]
    exact q.neg_mem h23
  · rintro rfl
    exact ⟨(v23).isPrime, over_23⟩

theorem lower_23_mass (k : ℕ) :
    FieldTarget.residueDegreeMass (FieldTarget.discriminant23QuadraticSubfield : Type) 23 k = 1 := by
  let : Fact (Nat.Prime 23) := ⟨by decide⟩
  let : (v23).asIdeal.LiesOver I23 := over_23
  let : (v23).asIdeal.IsPrime := (v23).isPrime
  have hf : (v23).asIdeal.inertiaDeg ℤ = 1 := by
    apply Nat.pow_right_injective (by decide : 1 < 23)
    change 23 ^ (v23).asIdeal.inertiaDeg ℤ = (23:ℕ)^1
    rw [Ideal.pow_inertiaDeg 23 (v23).asIdeal, discriminant23_ramifiedPrime_absNorm, pow_one]
  unfold residueDegreeMass primesAtExponent
  rw [Finset.sum_filter, lower_primes_23, Finset.sum_singleton]
  simp [hf]

/-- The principal ideal above 23 has relative residue degree one. -/
private theorem relative_23 (P : HeightOneSpectrum (𝓞 W)) (ho : P.asIdeal.LiesOver (v23).asIdeal) :
    P.asIdeal.inertiaDeg (𝓞 F23) = 1 := by
  have h := discriminant23_pairedClassLogWeight_eq v23 P ho 1
  rw [discriminant23PairedClassLogWeight, discriminant23_classWeight_at_ramifiedPrime,
    discriminant23_classWeight_at_ramifiedPrime] at h
  by_contra hn
  norm_num [Nat.dvd_one,hn] at h

/-- Over 23, containing 23 and containing the ramified generator are equivalent. -/
private theorem primes_23 :
    primesOverFinset I23 (𝓞 W) = primesOverFinset (v23).asIdeal (𝓞 W) := by
  let : Fact (Nat.Prime 23) := ⟨by decide⟩
  let : (I23).IsMaximal := Int.ideal_span_isMaximal_of_prime 23
  have hI : I23 ≠ ⊥ := by simp
  ext P
  rw [mem_primesOverFinset_iff hI, mem_primesOverFinset_iff (v23).ne_bot]
  constructor
  · rintro ⟨hP, ho⟩
    let : P.LiesOver I23 := ho
    have h23 : (23 : 𝓞 W) ∈ P := by
      simpa only [map_ofNat] using (Ideal.mem_of_liesOver P I23 (23:ℤ)).mp
        (by exact Ideal.subset_span (Set.mem_singleton _))
    refine ⟨hP, ⟨(v23).isMaximal.eq_of_le (Ideal.comap_ne_top _ hP.ne_top) ?_⟩⟩
    rw [discriminant23_ramifiedPrime_asIdeal, Ideal.span_singleton_le_iff_mem]
    change algebraMap (𝓞 F23) (𝓞 W) discriminant23RamifiedGenerator ∈ P
    apply hP.mem_of_pow_mem 2
    rw [← map_pow, discriminant23_ramifiedGenerator_sq, map_neg, map_ofNat]
    exact P.neg_mem h23
  · rintro ⟨hP, ho⟩
    let : P.LiesOver (v23).asIdeal := ho
    let : (v23).asIdeal.LiesOver I23 := over_23
    exact ⟨hP, Ideal.LiesOver.trans _ (v23).asIdeal _⟩

theorem upper_23_mass (k : ℕ) : residueDegreeMass W 23 k = 3 := by
  let : Fact (Nat.Prime 23) := ⟨by decide⟩
  let : (I23).IsMaximal := Int.ideal_span_isMaximal_of_prime 23
  let : (v23).asIdeal.IsMaximal := (v23).isMaximal
  obtain ⟨P₀⟩ := Ideal.nonempty_primesOver (R := 𝓞 F23) (S := 𝓞 W) (v23).asIdeal
  let P : HeightOneSpectrum (𝓞 W) :=
    ⟨P₀.val, P₀.property.1, Ideal.ne_bot_of_mem_primesOver (v23).ne_bot P₀.property⟩
  have card := discriminant23_relative_prime_count_mul_residue_degree v23 P P₀.property.2
  rw [relative_23 P P₀.property.2, mul_one] at card
  have hI : I23 ≠ ⊥ := by simp
  have one (Q : Ideal (𝓞 W)) (hQ : Q ∈ primesOverFinset I23 (𝓞 W)) :
      Q.inertiaDeg ℤ = 1 := by
    obtain ⟨hp,ho⟩ := (mem_primesOverFinset_iff hI (𝓞 W)).mp hQ
    let : Q.IsPrime := hp
    let : Q.LiesOver I23 := ho
    rw [primes_23] at hQ
    have hv := (mem_primesOverFinset_iff (v23).ne_bot (𝓞 W)).mp hQ
    let : Q.LiesOver (v23).asIdeal := hv.2
    let Z : HeightOneSpectrum (𝓞 W) := ⟨Q,hp,Ideal.ne_bot_of_mem_primesOver (v23).ne_bot hv⟩
    have hf : Q.inertiaDeg (𝓞 F23) = 1 := relative_23 Z hv.2
    have hn := Ideal.absNorm_pow_inertiaDeg (v23).asIdeal Q
    rw [discriminant23_ramifiedPrime_absNorm,hf] at hn
    exact Nat.pow_right_injective (by decide : 1 < 23) ((Ideal.pow_inertiaDeg 23 Q).trans hn.symm)
  unfold residueDegreeMass primesAtExponent
  rw [Finset.sum_filter]
  calc
    _ = ∑ _Q ∈ primesOverFinset I23 (𝓞 W), (1 : ℕ) := by
      apply Finset.sum_congr rfl
      intro Q hQ
      simp only [one Q hQ, one_dvd, ite_true]
    _ = 3 := by rw [primes_23]; simpa using card

#print axioms lower_23_mass
#print axioms upper_23_mass
end PrimeOrb.Continuous

