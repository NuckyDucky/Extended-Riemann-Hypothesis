import Discriminant23CMHeckeCharacter
import Mathlib.RingTheory.ClassGroup.ExtendedHom

/-!
# Actual conjugation and ideal-class inversion for discriminant -23

The existing integral generator satisfies `ω² = ω - 6`.  Under a complex
embedding this forces `conj ω = 1 - ω`, so the actual CM conjugation exchanges
the two existing norm-two residue ideals.  Their inverse-class relation and
the existing three-class enumeration then prove inversion on every ideal
class.  The final theorem states this identity for the exact finite-prime
fractional ideals used by the original discriminant-23 character.

All arithmetic objects and character definitions are retained.  Conjugation
and class inversion are proved here, with no new hypothesis asserting either.
-/

noncomputable section

namespace FieldTarget

open scoped NumberField nonZeroDivisors
open NumberField IsDedekindDomain ClassFieldTheory
open DedekindZetaZeroFree.AbelianQuotient

local notation "F23" => (discriminant23QuadraticSubfield : Type)
local notation "C23" => ClassGroup (𝓞 F23)
local notation "ω" => discriminant23Omega

attribute [local instance] discriminant23CMType

local notation "σ" => AlgEquiv.toRingEquiv (IsCMField.ringOfIntegersComplexConj F23)

/-- The actual CM conjugation sends the existing integral generator to its
other quadratic root. -/
theorem discriminant23Omega_complexConj : σ ω = 1 - ω := by
  let e : F23 →+* ℂ := Classical.choice (inferInstance : Nonempty (F23 →+* ℂ))
  let z : ℂ := e (ω : F23)
  have hw : (ω : F23) ^ 2 = (ω : F23) - 6 := by
    change (algebraMap (𝓞 F23) F23 ω) ^ 2 = algebraMap (𝓞 F23) F23 ω - 6
    simpa only [map_pow, map_sub, map_ofNat] using
      congrArg (algebraMap (𝓞 F23) F23) discriminant23Omega_sq
  have hz : z ^ 2 = z - 6 := by
    simpa only [map_pow, map_sub, map_ofNat] using congrArg e hw
  have hre : z.re * z.re - z.im * z.im = z.re - 6 := by
    simpa only [pow_two, Complex.mul_re, Complex.sub_re, Complex.re_ofNat] using
      congrArg Complex.re hz
  have him : z.re * z.im + z.im * z.re = z.im := by
    simpa only [pow_two, Complex.mul_im, Complex.sub_im, Complex.im_ofNat, sub_zero] using
      congrArg Complex.im hz
  have him_ne : z.im ≠ 0 := by
    intro hzero
    rw [hzero] at hre
    nlinarith only [hre, sq_nonneg (2 * z.re - 1)]
  have hprod : (2 * z.re - 1) * z.im = 0 := by
    nlinarith only [him]
  have hreal : 2 * z.re - 1 = 0 := (mul_eq_zero.mp hprod).resolve_right him_ne
  have hconj : star z = 1 - z := by
    apply Complex.ext
    · change z.re = 1 - z.re
      linarith only [hreal]
    · change -z.im = 0 - z.im
      simp only [zero_sub]
  apply RingOfIntegers.coe_injective
  apply e.injective
  change e (IsCMField.complexConj F23 (ω : F23)) = e (1 - (ω : F23))
  rw [IsCMField.complexEmbedding_complexConj, map_sub, map_one]
  exact hconj

/-- CM conjugation exchanges the original norm-two residue ideals. -/
theorem discriminant23NormTwoIdeal_complexConj :
    discriminant23NormTwoIdeal.map (σ : 𝓞 F23 →+* 𝓞 F23) =
      discriminant23NormTwoConjugateIdeal := by
  have hpre : discriminant23NormTwoConjugateIdeal.comap
      (σ : 𝓞 F23 →+* 𝓞 F23) = discriminant23NormTwoIdeal := by
    ext x
    obtain ⟨m, n, rfl⟩ : ∃ m n : ℤ, x = (m : 𝓞 F23) + n * ω :=
      ⟨_, _, discriminant23Integers_coordinates x⟩
    have hcoords : σ ((m : 𝓞 F23) + n * ω) =
        ((m + n : ℤ) : 𝓞 F23) + (-n : ℤ) * ω := by
      simp only [map_add, map_mul, map_intCast, discriminant23Omega_complexConj]
      push_cast
      ring
    have h6 : (6 : ZMod 2) = 0 := by
      change ((6 : ℕ) : ZMod 2) = 0
      exact (ZMod.natCast_eq_zero_iff 6 2).mpr ⟨3, rfl⟩
    have hrootOne : (1 : ZMod 2) ^ 2 - 1 + 6 = 0 := by
      simp [h6]
    have hrootZero : (0 : ZMod 2) ^ 2 - 0 + 6 = 0 := by
      simp [h6]
    change
      discriminant23ResidueHom (1 : ZMod 2) hrootOne
          (σ ((m : 𝓞 F23) + n * ω)) = 0 ↔
        discriminant23ResidueHom (0 : ZMod 2) hrootZero
          ((m : 𝓞 F23) + n * ω) = 0
    rw [hcoords, discriminant23ResidueHom_apply, discriminant23ResidueHom_apply]
    have hcancel : ((m + n : ℤ) : ZMod 2) + ((-n : ℤ) : ZMod 2) * 1 =
        (m : ZMod 2) := by
      push_cast
      ring
    rw [hcancel, mul_zero, add_zero]
  rw [← hpre]
  exact Ideal.map_comap_eq_self_of_equiv σ discriminant23NormTwoConjugateIdeal

/-- The actual CM conjugation acting through Mathlib's original class-group
functor on ring isomorphisms. -/
def discriminant23ClassGroupConjugation : C23 ≃* C23 :=
  ClassGroup.mulEquiv σ

theorem discriminant23ClassGroupConjugation_normTwoClass :
    discriminant23ClassGroupConjugation discriminant23NormTwoClass =
      discriminant23NormTwoClass⁻¹ := by
  calc
    discriminant23ClassGroupConjugation discriminant23NormTwoClass =
        ClassGroup.mk0 discriminant23NormTwoConjugateRepresentative := by
      change ClassGroup.mulEquiv σ
        (ClassGroup.mk0 discriminant23NormTwoRepresentative) = _
      rw [ClassGroup.mulEquiv_mk0]
      apply congrArg (fun I : (Ideal (𝓞 F23))⁰ ↦ ClassGroup.mk0 I)
      apply Subtype.ext
      exact discriminant23NormTwoIdeal_complexConj
    _ = discriminant23NormTwoClass⁻¹ := discriminant23_normTwoConjugate_class

/-- Conjugation is inversion on every class of the actual discriminant-23
field, using the already proved exhaustive three-class description. -/
theorem discriminant23ClassGroupConjugation_eq_inv (C : C23) :
    discriminant23ClassGroupConjugation C = C⁻¹ := by
  rcases discriminant23_class_candidates C with rfl | rfl | rfl
  · simp only [map_one, inv_one]
  · exact discriminant23ClassGroupConjugation_normTwoClass
  · rw [map_inv, discriminant23ClassGroupConjugation_normTwoClass]

/-- Conjugate finite places have inverse classes in the exact fractional-ideal
representatives used by the original finite-idele character. -/
theorem discriminant23PrimeClass_star (v : FinPlace F23) :
    ClassGroup.mk F23 (finitePrimeFractionalIdeal (star v)) =
      (ClassGroup.mk F23 (finitePrimeFractionalIdeal v))⁻¹ := by
  let I : (Ideal (𝓞 F23))⁰ :=
    ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩
  let J : (Ideal (𝓞 F23))⁰ :=
    ⟨(star v).asIdeal, mem_nonZeroDivisors_of_ne_zero (star v).ne_bot⟩
  have hmap : v.asIdeal.map (σ : 𝓞 F23 →+* 𝓞 F23) = (star v).asIdeal := by
    ext x
    rw [Ideal.mem_map_iff_of_surjective (σ : 𝓞 F23 →+* 𝓞 F23) (RingEquiv.surjective σ),
      mem_star_place]
    constructor
    · rintro ⟨y, hy, rfl⟩
      change star (star y) ∈ v.asIdeal
      simpa only [star_star] using hy
    · intro hx
      refine ⟨star x, hx, ?_⟩
      change star (star x) = x
      exact star_star x
  have hclass : ClassGroup.mk0 J = (ClassGroup.mk0 I)⁻¹ := by
    calc
      ClassGroup.mk0 J = discriminant23ClassGroupConjugation (ClassGroup.mk0 I) := by
        change _ = ClassGroup.mulEquiv σ (ClassGroup.mk0 I)
        rw [ClassGroup.mulEquiv_mk0]
        apply congrArg (fun A : (Ideal (𝓞 F23))⁰ ↦ ClassGroup.mk0 A)
        apply Subtype.ext
        exact hmap.symm
      _ = (ClassGroup.mk0 I)⁻¹ := discriminant23ClassGroupConjugation_eq_inv _
  change ClassGroup.mk F23 (FractionalIdeal.mk0 F23 J) =
    (ClassGroup.mk F23 (FractionalIdeal.mk0 F23 I))⁻¹
  simpa only [ClassGroup.mk_mk0] using hclass

end FieldTarget

end
