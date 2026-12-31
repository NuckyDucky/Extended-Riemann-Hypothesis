import OrbSextic
import DedekindGaloisSplitCells
import Discriminant23CubicRootTrace

/-!
The actual rational-prime-power coefficients for Lemma 25.1 away from 23.
The construction of the three prime ideals and the split tests in
unramified_mass follow discriminant23CubicRootCount_eq_split_indicators
in Discriminant23CubicRootTrace.lean. We retain every positive exponent
and work with the residue-degree masses before multiplying by log p.
-/
noncomputable section
namespace PrimeOrb.Continuous
open FieldTarget Finset IsDedekindDomain NumberField
open SuperZetaResearch.Discriminant23SplitMass
open scoped NumberField
attribute [local instance 3000] instDecidableEqFin
open private inertiaDegIn_rat_eq sexticSplit_iff_inertiaDegIn from Discriminant23FactorialTwoCutoff
open private galois_unramified_prime_count from DedekindGaloisSplitCells
open private perm_cube_eq_one_iff_sign from S3QuadraticSign
open private discriminant23_not_dvd_discr from Discriminant23CubicRootTrace

local notation "F23" => (discriminant23QuadraticSubfield : Type)
local notation "L23" => Discriminant23GaloisField
set_option maxHeartbeats 2300000
set_option maxRecDepth 7300

theorem fixes_iff (σ : Gal(L23/ℚ)) :
    σ ∈ discriminant23QuadraticSubfield.fixingSubgroup ↔ σ^3 = 1 := by
  rw [← discriminant23_sign_eq_one_iff_fixes_quadratic,discriminant23PermutationSign]
  have h := perm_cube_eq_one_iff_sign (discriminant23GaloisPermutation σ)
  rw [← map_pow, ← map_one discriminant23GaloisPermutation,
    discriminant23GaloisPermutation.injective.eq_iff] at h
  exact (h.trans (by rw [Units.ext_iff]; rfl)).symm

theorem two_or_three (σ : Gal(L23/ℚ)) : σ^3 = 1 ∨ σ^2 = 1 := by
  have all : ∀ g : Equiv.Perm (Fin 3), g^3 = 1 ∨ g^2 = 1 := by decide +kernel
  have h := all (discriminant23GaloisPermutation σ)
  rw [← map_pow,← map_pow,← map_one discriminant23GaloisPermutation,
      discriminant23GaloisPermutation.injective.eq_iff,
      discriminant23GaloisPermutation.injective.eq_iff] at h
  exact h

open scoped Classical

theorem six_power (σ : Gal(L23/ℚ)) (k : ℕ) :
    (if σ^k = 1 then 6 else 0) +
      (if (σ ≠ 1 ∧ σ^3 = 1) ∧ ¬ 3 ∣ k then 6 else 0) =
      3 * (if (σ^k)^3 = 1 then 2 else 0) := by
  by_cases h : σ = 1
  · simp [h]
  by_cases hc : σ^3 = 1
  · have hd := orderOf_dvd_iff_pow_eq_one.mpr hc
    have ho : orderOf σ = 3 :=
      ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp hd).resolve_left
        (fun e => h (orderOf_eq_one_iff.mp e))
    have cond : σ^k = 1 ↔ 3 ∣ k := by rw [← orderOf_dvd_iff_pow_eq_one,ho]
    have he : (σ^k)^3 = 1 := by rw [← pow_mul,mul_comm,pow_mul,hc,one_pow]
    by_cases h3 : 3 ∣ k <;> simp [he,cond,h,hc,h3]
  · have h2 := (two_or_three σ).resolve_left hc
    have he : (σ^k)^3 = σ^k := by
      rw [pow_succ,← pow_mul,mul_comm k,pow_mul,h2,one_pow,one_mul]
    by_cases e : σ^k = 1 <;> simp [he,hc,e]

theorem unramified_mass {p : ℕ} (hp : p.Prime) (h23 : p ≠ 23) (k : ℕ) :
    residueDegreeMass L23 p k + (if Sextic.tag23 p = 2 ∧ ¬ 3 ∣ k then 6 else 0) =
      3 * residueDegreeMass F23 p k := by
  let : Algebra.IsQuadraticExtension ℚ F23 := ⟨discriminant23QuadraticSubfield_finrank⟩
  let q := cutoffRationalPrime hp
  have hNorm : q.asIdeal.absNorm = p := cutoffRationalSpan_absNorm p
  let : q.asIdeal.IsMaximal := q.isMaximal
  obtain ⟨Q₀⟩ := Ideal.nonempty_primesOver (R := 𝓞 ℚ) (S := 𝓞 F23) q.asIdeal
  let Q : HeightOneSpectrum (𝓞 F23) :=
    ⟨Q₀.val, Q₀.property.1, Ideal.ne_bot_of_mem_primesOver q.ne_bot Q₀.property⟩
  let hQ : Q.asIdeal.LiesOver q.asIdeal := Q₀.property.2
  let : Q.asIdeal.LiesOver q.asIdeal := hQ
  let : Q.asIdeal.IsMaximal := Q.isMaximal
  obtain ⟨P₀⟩ := Ideal.nonempty_primesOver (R := 𝓞 F23) (S := 𝓞 L23) Q.asIdeal
  let P : HeightOneSpectrum (𝓞 L23) :=
    ⟨P₀.val, P₀.property.1, Ideal.ne_bot_of_mem_primesOver Q.ne_bot P₀.property⟩
  let hP : P.asIdeal.LiesOver Q.asIdeal := P₀.property.2
  let : P.asIdeal.LiesOver Q.asIdeal := hP
  let hOver : P.asIdeal.LiesOver q.asIdeal := Ideal.LiesOver.trans _ Q.asIdeal _
  let : P.asIdeal.LiesOver q.asIdeal := hOver
  let σ := discriminant23RationalFrobenius P
  have hσ := discriminant23RationalFrobenius_isArith P
  have hDisc := discriminant23_not_dvd_discr hp h23
  have hOrder := orderOf_isArithFrobAt_eq_inertiaDeg q P hOver
    (discriminant23_galois_unramified_at_rat_prime q (hNorm.trans_ne h23) P hOver) σ hσ
  have hTop : σ = 1 ↔ rationalPrimeSplitsCompletely L23 p := by
    rw [sexticSplit_iff_inertiaDegIn hp hDisc.2, ← orderOf_eq_one_iff, hOrder]
    change _ ↔ q.asIdeal.inertiaDegIn (𝓞 L23) = 1
    rw [Ideal.inertiaDegIn_eq_inertiaDeg q.asIdeal P.asIdeal Gal(L23/ℚ)]
  have hBot : σ ∈ discriminant23QuadraticSubfield.fixingSubgroup ↔ rationalPrimeSplitsCompletely F23 p := by
    have hFix := discriminant23_frobenius_pow_fixes_quadratic_iff q (hNorm.trans_ne h23) Q P hQ hP σ hσ 1
    simp only [pow_one, Nat.dvd_one] at hFix
    let I : Ideal ℤ := Ideal.span {(p : ℤ)}
    have hCount := galois_unramified_prime_count F23 hp hDisc.1
    have hf : I.inertiaDegIn (𝓞 F23) = Q.asIdeal.inertiaDeg (𝓞 ℚ) := by
      rw [← inertiaDegIn_rat_eq F23 hp]
      exact Ideal.inertiaDegIn_eq_inertiaDeg q.asIdeal Q.asIdeal Gal(F23/ℚ)
    rw [hFix, ← hf]
    change I.inertiaDegIn (𝓞 F23) = 1 ↔ _
    change (I.primesOver (𝓞 F23)).ncard * I.inertiaDegIn (𝓞 F23) = Module.finrank ℚ F23 at hCount
    constructor
    · intro h
      exact (mul_one _).symm.trans (h ▸ hCount)
    · intro h
      change (I.primesOver (𝓞 F23)).ncard = Module.finrank ℚ F23 at h
      rw [h] at hCount
      exact Nat.eq_of_mul_eq_mul_left Module.finrank_pos (hCount.trans (mul_one _).symm)
  let I : Ideal ℤ := Ideal.span {(p : ℤ)}
  have top : I.inertiaDegIn (𝓞 L23) ∣ k ↔ σ ^ k = 1 := by
    rw [← orderOf_dvd_iff_pow_eq_one,hOrder]
    have f : I.inertiaDegIn (𝓞 L23) = P.asIdeal.inertiaDeg (𝓞 ℚ) := by
      rw [← inertiaDegIn_rat_eq L23 hp]
      exact Ideal.inertiaDegIn_eq_inertiaDeg q.asIdeal P.asIdeal Gal(L23/ℚ)
    rw [f]
  have bot : I.inertiaDegIn (𝓞 F23) ∣ k ↔ (σ ^ k)^3 = 1 := by
    have f : I.inertiaDegIn (𝓞 F23) = Q.asIdeal.inertiaDeg (𝓞 ℚ) := by
      rw [← inertiaDegIn_rat_eq F23 hp]
      exact Ideal.inertiaDegIn_eq_inertiaDeg q.asIdeal Q.asIdeal Gal(F23/ℚ)
    rw [f, ← fixes_iff]
    exact (discriminant23_frobenius_pow_fixes_quadratic_iff q (hNorm.trans_ne h23)
      Q P hQ hP σ hσ k).symm
  have tag : Sextic.tag23 p = 2 ↔ σ ≠ 1 ∧ σ^3 = 1 := by
    rw [← fixes_iff,hBot,Ne,hTop,Sextic.tag23]
    by_cases h : rationalPrimeSplitsCompletely L23 p
    · simp [h] <;> decide
    by_cases g : rationalPrimeSplitsCompletely F23 p
    · simp [h,g]
    · simp [h,g] <;> decide
  rw [residueDegreeMass_of_unramified_galois_prime L23 hp hDisc.2,
      residueDegreeMass_of_unramified_galois_prime F23 hp hDisc.1,
      discriminant23QuadraticSubfield_finrank,discriminant23_galois_field_finrank]
  simp only [tag,top,bot]
  exact six_power σ k

end PrimeOrb.Continuous
#print axioms PrimeOrb.Continuous.fixes_iff
#print axioms PrimeOrb.Continuous.two_or_three
#print axioms PrimeOrb.Continuous.six_power
#print axioms PrimeOrb.Continuous.unramified_mass
