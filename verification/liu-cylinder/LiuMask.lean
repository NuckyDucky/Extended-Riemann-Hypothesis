import LiuReading
import GaussianNormWitnessCells

/-!
The project's polynomial product distinguishes split primes at every
sufficiently late shift. One product suffices for all shifts at a given
width and height. This file uses the arithmetic side of the cylinder.
-/
noncomputable section
namespace FieldTarget.LiuMask
open NumberField IsDedekindDomain LiuPrime LiuDifference LiuParity
open scoped NumberField Classical

variable (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]

local instance : MulSemiringAction Gal(K/ℚ) (𝓞 K) :=
  IsIntegralClosure.MulSemiringAction ℤ ℚ K (𝓞 K)

local instance : IsGaloisGroup Gal(K/ℚ) ℤ (𝓞 K) :=
  IsGaloisGroup.of_isFractionRing Gal(K/ℚ) ℤ (𝓞 K) ℚ K

/-- Match the place test to the prime ideal count directly. -/
theorem split_count (p : Nat.Primes) :
    Split K p ↔ rationalPrimeSplitsCompletely K p.val := by
  let I := Ideal.span ({(p.val : ℤ)} : Set ℤ)
  let : Fact p.val.Prime := ⟨p.property⟩
  let : I.IsMaximal := Int.ideal_span_isMaximal_of_prime p.val
  have hI : I ≠ ⊥ := by simp [I,p.property.ne_zero]
  have calcDeg (v : HeightOneSpectrum (𝓞 K)) (hv : Ideal.absNorm (v.asIdeal.under ℤ) = p.val) :
      (I.primesOver (𝓞 K)).ncard *
        (v.asIdeal.ramificationIdx ℤ * v.asIdeal.inertiaDeg ℤ) = Module.finrank ℚ K := by
    let : v.asIdeal.LiesOver I := by
      refine ⟨?_⟩
      unfold I
      rw [← hv]
      simp
    have h := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn I (𝓞 K) Gal(K/ℚ)
    rw [Ideal.ramificationIdxIn_eq_ramificationIdx I v.asIdeal Gal(K/ℚ),
        Ideal.inertiaDegIn_eq_inertiaDeg I v.asIdeal Gal(K/ℚ), IsGalois.card_aut_eq_finrank] at h
    exact h
  change Split K p ↔ (I.primesOver (𝓞 K)).ncard = Module.finrank ℚ K
  constructor
  · intro hs
    obtain ⟨Q⟩ := Ideal.nonempty_primesOver (S := 𝓞 K) I
    let : Q.val.LiesOver I := Q.property.2
    let v : HeightOneSpectrum (𝓞 K) :=
      ⟨Q.val,Q.property.1,Ideal.ne_bot_of_liesOver_of_ne_bot hI Q.val⟩
    have hv : Ideal.absNorm (v.asIdeal.under ℤ) = p.val := by
      change Ideal.absNorm (Q.val.under ℤ) = p.val
      rw [← (Ideal.liesOver_iff Q.val I).mp Q.property.2]
      simp [I]
    simpa only [hs v hv,mul_one] using calcDeg v hv
  · intro hs v hv
    have h := calcDeg v hv
    rw [hs] at h
    exact Nat.eq_of_mul_eq_mul_left Module.finrank_pos (h.trans (mul_one _).symm)

/-- Divisibility of a single product of polynomial values labels all the good primes. -/
def mask (a : 𝓞 K) (m : ℕ) : ℕ := cutoffValueProduct (minpoly ℤ a) m

def threshold (a : 𝓞 K) := RingOfIntegers.exponent a + (discr K).natAbs

theorem mask_iff (a : 𝓞 K) (ha : 0 < RingOfIntegers.exponent a) (p : Nat.Primes)
    (hp : threshold K a < p.val) {m : ℕ} (hm : p.val ≤ m) :
    p.val ∣ mask K a m ↔ Split K p := by
  unfold threshold at hp
  have he : ¬ p.val ∣ RingOfIntegers.exponent a := fun hd => by
    have := Nat.le_of_dvd ha hd
    omega
  have hd : ¬ (p.val : ℤ) ∣ discr K := fun hd => by
    have hnat : p.val ∣ (discr K).natAbs := by
      simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hd
    have := Nat.le_of_dvd (Int.natAbs_pos.mpr (discr_ne_zero K)) hnat
    omega
  rw [mask, backward_dvd_value_product_iff K a p.property he hm,
    residueDegreeMass_one_eq_splitDegree K p.property hd, split_count K p]
  split <;> simp_all [Module.finrank_pos]

open LiuReading

/-- The same D works at every permitted shift and every prime in its band. -/
theorem mesh (a : 𝓞 K) (ha : 0 < RingOfIntegers.exponent a)
    {δ T : ℝ} (hd : δ < 1/4) (hT : 100 + 4*(threshold K a:ℝ) ≤ T)
    (i : ℕ) (hi : (i:ℝ)/T ≤ δ*T) (p : Nat.Primes) (hp : band δ T i p) :
    Split K p ↔ p.val ∣ mask K a (cutoff δ T) :=
  (mask_iff K a ha p (beyond _ hd hT hi hp)
    (within (by linarith [Nat.cast_nonneg (α := ℝ) (threshold K a)]) hp)).symm

theorem field_iff (a : 𝓞 K) (ha : 0 < RingOfIntegers.exponent a) :
    Reads (Module.finrank ℚ K) (mask K a) ↔ LiuPrime.Test K :=
  reads_iff K _ (threshold K a) fun p hp _ hm => mask_iff K a ha p hp hm

/-- Each field fixes its integral element once, before choosing any windows. -/
def All : Prop := ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
  ∃ a : 𝓞 L, 0 < RingOfIntegers.exponent a ∧ Reads (Module.finrank ℚ L) (mask L a)

theorem all_iff : All ↔ LiuPrime.Bound := by
  constructor
  · intro h L _ _ _
    obtain ⟨a,ha,hb⟩ := h L
    exact (field_iff L a ha).mp hb
  · intro h L _ _ _
    obtain ⟨a,ha⟩ := exists_integral_element_exponent_pos L
    exact ⟨a,ha,(field_iff L a ha).mpr (h L)⟩

end FieldTarget.LiuMask
end

#print axioms FieldTarget.LiuMask.mesh
#print axioms FieldTarget.LiuMask.all_iff
#print axioms FieldTarget.LiuMask.split_count
#print axioms FieldTarget.LiuMask.mask_iff
