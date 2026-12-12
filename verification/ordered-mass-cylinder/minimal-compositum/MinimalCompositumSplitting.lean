import MinimalCompositumFields
import Discriminant23ContourWindow
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal

namespace FieldTarget.MinimalCompositum

open IsDedekindDomain IntermediateField SuperZetaResearch.Discriminant23SplitMass
open scoped NumberField
open private split_iff_inertiaDegIn from Discriminant23ContourWindow
open private unramifiedAt_of_ratPrimeAbsNorm_not_dvd from Discriminant23RationalFrobenius

noncomputable section

theorem split_iff_of_equiv (E F : Type*) [Field E] [NumberField E] [Field F] [NumberField F]
    [IsGalois ℚ E] [IsGalois ℚ F] (e : E ≃ₐ[ℚ] F) {p : ℕ} (hp : p.Prime)
    (he : ¬ (p : ℤ) ∣ NumberField.discr E) :
    rationalPrimeSplitsCompletely E p ↔ rationalPrimeSplitsCompletely F p := by
  have hf : ¬ (p : ℤ) ∣ NumberField.discr F := by
    rwa [← NumberField.discr_eq_discr_of_algEquiv E e]
  constructor
  · intro h
    let : Algebra F E := e.symm.toAlgHom.toRingHom.toAlgebra
    exact rationalPrimeSplitsCompletely_of_tower F E hp hf he h
  · intro h
    let : Algebra E F := e.toAlgHom.toRingHom.toAlgebra
    exact rationalPrimeSplitsCompletely_of_tower E F hp he hf h

private theorem split_iff_local_inertia (E : Type*) [Field E] [NumberField E] [IsGalois ℚ E]
    {p : ℕ} (hp : p.Prime) (hd : ¬ (p : ℤ) ∣ NumberField.discr E)
    (P : HeightOneSpectrum (𝓞 E)) (hP : P.asIdeal.LiesOver (cutoffRationalPrime hp).asIdeal) :
    rationalPrimeSplitsCompletely E p ↔ P.asIdeal.inertiaDeg (𝓞 ℚ) = 1 := by
  let : P.asIdeal.LiesOver (cutoffRationalPrime hp).asIdeal := hP
  rw [← split_iff_inertiaDegIn E hp hd]
  change ((cutoffRationalPrime hp).asIdeal.inertiaDegIn (𝓞 E) = 1) ↔ _
  rw [Ideal.inertiaDegIn_eq_inertiaDeg _ P.asIdeal Gal(E/ℚ)]

/-- Complete splitting in a Galois subfield is detected by the top Frobenius fixing it. -/
theorem split_iff_frobenius_fixes (E : Type*) [Field E] [NumberField E] [IsGalois ℚ E]
    (F : IntermediateField ℚ E) [IsGalois ℚ ↥F] {p : ℕ} (hp : p.Prime)
    (hF : ¬ (p : ℤ) ∣ NumberField.discr ↥F) (hE : ¬ (p : ℤ) ∣ NumberField.discr E)
    (P : HeightOneSpectrum (𝓞 E)) (hP : P.asIdeal.LiesOver (cutoffRationalPrime hp).asIdeal) :
    rationalPrimeSplitsCompletely ↥F p ↔
      arithFrobAt (𝓞 ℚ) Gal(E/ℚ) P.asIdeal ∈ F.fixingSubgroup := by
  let Q : HeightOneSpectrum (𝓞 ↥F) := P.under (𝓞 ↥F)
  let : P.asIdeal.LiesOver (cutoffRationalPrime hp).asIdeal := hP
  let : P.asIdeal.LiesOver Q.asIdeal := ⟨rfl⟩
  have hQ : Q.asIdeal.LiesOver (cutoffRationalPrime hp).asIdeal :=
    Ideal.LiesOver.tower_bot P.asIdeal Q.asIdeal _
  have hUnram : Algebra.IsUnramifiedAt (𝓞 ℚ) P.asIdeal := by
    apply unramifiedAt_of_ratPrimeAbsNorm_not_dvd E (cutoffRationalPrime hp) P hP
    simpa only [cutoffRationalPrime, cutoffRationalSpan_absNorm] using hE
  let σ := arithFrobAt (𝓞 ℚ) Gal(E/ℚ) P.asIdeal
  have hσ : IsArithFrobAt (𝓞 ℚ) σ P.asIdeal := .arithFrobAt (𝓞 ℚ) Gal(E/ℚ) P.asIdeal
  have hFix := frobenius_pow_mem_fixingSubgroup_iff F (cutoffRationalPrime hp) Q P hQ
    (inferInstance : P.asIdeal.LiesOver Q.asIdeal) hUnram σ hσ 1
  rw [pow_one, Nat.dvd_one] at hFix
  exact (split_iff_local_inertia ↥F hp hF Q hQ).trans hFix.symm

/-- At unramified primes a compositum splits exactly when both factors split. -/
theorem split_compositum_iff (E : Type*) [Field E] [NumberField E] [IsGalois ℚ E]
    (F G : IntermediateField ℚ E) [IsGalois ℚ ↥F] [IsGalois ℚ ↥G]
    (hSup : F ⊔ G = ⊤) {p : ℕ} (hp : p.Prime)
    (hF : ¬ (p : ℤ) ∣ NumberField.discr ↥F) (hG : ¬ (p : ℤ) ∣ NumberField.discr ↥G)
    (hE : ¬ (p : ℤ) ∣ NumberField.discr E) :
    rationalPrimeSplitsCompletely E p ↔
      rationalPrimeSplitsCompletely ↥F p ∧ rationalPrimeSplitsCompletely ↥G p := by
  let J := cutoffRationalPrime hp
  let : J.asIdeal.IsPrime := J.isPrime
  obtain ⟨P⟩ := Ideal.nonempty_primesOver (S := 𝓞 E) J.asIdeal
  let Q : HeightOneSpectrum (𝓞 E) :=
    ⟨P.val, P.property.1, Ideal.ne_bot_of_mem_primesOver J.ne_bot P.property⟩
  have hQ : Q.asIdeal.LiesOver J.asIdeal := P.property.2
  let σ := arithFrobAt (𝓞 ℚ) Gal(E/ℚ) Q.asIdeal
  have hσ : IsArithFrobAt (𝓞 ℚ) σ Q.asIdeal := .arithFrobAt (𝓞 ℚ) Gal(E/ℚ) Q.asIdeal
  have hu : Algebra.IsUnramifiedAt (𝓞 ℚ) Q.asIdeal := by
    apply unramifiedAt_of_ratPrimeAbsNorm_not_dvd E J Q hQ
    simpa only [J, cutoffRationalPrime, cutoffRationalSpan_absNorm] using hE
  change rationalPrimeSplitsCompletely E p ↔ _
  rw [split_iff_local_inertia E hp hE Q hQ,
    ← orderOf_isArithFrobAt_eq_inertiaDeg J Q hQ hu σ hσ, orderOf_eq_one_iff,
    split_iff_frobenius_fixes E F hp hF hE Q hQ,
    split_iff_frobenius_fixes E G hp hG hE Q hQ]
  change σ = 1 ↔ σ ∈ F.fixingSubgroup ⊓ G.fixingSubgroup
  rw [← fixingSubgroup_sup, hSup, fixingSubgroup_top, Subgroup.mem_bot]

#print axioms FieldTarget.MinimalCompositum.split_iff_of_equiv
#print axioms FieldTarget.MinimalCompositum.split_iff_frobenius_fixes
#print axioms FieldTarget.MinimalCompositum.split_compositum_iff

end
end FieldTarget.MinimalCompositum
