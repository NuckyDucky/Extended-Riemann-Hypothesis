import Discriminant23ThetaCharacter
import Lib.ClassField.Places.AdeleNorm

/-!
# The discriminant-23 class character on finite ideles

Compose the upstream divisor homomorphism with the existing class character.
The chosen divisor map retains its supplied principal-idele and uniformizer
identities, so the resulting finite-idele character uses the project's actual
prime-ideal coefficients and Euler product.

This algebraic bridge does not assert continuity, extension to full ideles,
anticyclotomic compatibility, or identification with an upstream HeckeChar.
Those are separate entries in the bridge map.
-/

noncomputable section

namespace FieldTarget

open scoped NumberField BigOperators nonZeroDivisors
open Algebra FractionalIdeal NumberField IsDedekindDomain ClassFieldTheory
open IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open NumberField.Units DedekindZetaZeroFree.AbelianQuotient

local notation "F23" => (discriminant23QuadraticSubfield : Type)
local notation "C23" => ClassGroup (𝓞 F23)

/-- Use the divisor homomorphism together with its full upstream specification. -/
def discriminant23FiniteIdeleDivisor :
    (𝔸f F23)ˣ →* (FractionalIdeal (nonZeroDivisors (𝓞 F23)) F23)ˣ :=
  (exists_idele_divisor_hom (K := F23)).choose

theorem discriminant23FiniteIdeleDivisor_principal (x : F23ˣ) :
    discriminant23FiniteIdeleDivisor (principalIdele x) =
      toPrincipalIdeal (𝓞 F23) F23 x :=
  (exists_idele_divisor_hom (K := F23)).choose_spec.2.2.2 x

theorem discriminant23FiniteIdeleDivisor_atUnif (v : FinPlace F23) :
    discriminant23FiniteIdeleDivisor (locIdele v (uniformizer v)) =
      finitePrimeFractionalIdeal v :=
  (exists_idele_divisor_hom (K := F23)).choose_spec.2.2.1 v

/-- The ideal class of the chosen finite-idele divisor. -/
def discriminant23FiniteIdeleClass : (𝔸f F23)ˣ →* C23 :=
  (ClassGroup.mk F23).comp discriminant23FiniteIdeleDivisor

theorem discriminant23FiniteIdeleClass_principal (x : F23ˣ) :
    discriminant23FiniteIdeleClass (principalIdele x) = 1 := by
  change ClassGroup.mk F23
    (discriminant23FiniteIdeleDivisor (principalIdele x)) = 1
  rw [discriminant23FiniteIdeleDivisor_principal]
  apply (ClassGroup.equiv F23).injective
  have hx : toPrincipalIdeal (𝓞 F23) F23 x ∈
      (toPrincipalIdeal (𝓞 F23) F23).range := ⟨x, rfl⟩
  simpa [FractionalIdeal.canonicalEquiv_self] using
    (QuotientGroup.eq_one_iff.mpr hx)

theorem discriminant23FiniteIdeleClass_atUnif (v : FinPlace F23) :
    discriminant23FiniteIdeleClass (locIdele v (uniformizer v)) =
      ClassGroup.mk F23 (finitePrimeFractionalIdeal v) := by
  change ClassGroup.mk F23
    (discriminant23FiniteIdeleDivisor (locIdele v (uniformizer v))) = _
  rw [discriminant23FiniteIdeleDivisor_atUnif]

/-- The actual class character pulled back to finite ideles. -/
def discriminant23FiniteIdeleCharacter : (𝔸f F23)ˣ →* Circle :=
  discriminant23CircleCharacter.comp discriminant23FiniteIdeleClass

theorem discriminant23FiniteIdeleCharacter_apply (a : (𝔸f F23)ˣ) :
    discriminant23FiniteIdeleCharacter a =
      discriminant23CircleCharacter (discriminant23FiniteIdeleClass a) := rfl

theorem discriminant23FiniteIdeleCharacter_cube (a : (𝔸f F23)ˣ) :
    discriminant23FiniteIdeleCharacter a ^ 3 = 1 :=
  discriminant23CircleCharacter_cube (discriminant23FiniteIdeleClass a)

theorem discriminant23FiniteIdeleCharacter_principal (x : F23ˣ) :
    discriminant23FiniteIdeleCharacter (principalIdele x) = 1 := by
  rw [discriminant23FiniteIdeleCharacter_apply,
    discriminant23FiniteIdeleClass_principal, map_one]

theorem discriminant23FiniteIdeleCharacter_atUnif (v : FinPlace F23) :
    discriminant23FiniteIdeleCharacter (locIdele v (uniformizer v)) =
      discriminant23CircleCharacter
        (ClassGroup.mk F23 (finitePrimeFractionalIdeal v)) := by
  rw [discriminant23FiniteIdeleCharacter_apply, discriminant23FiniteIdeleClass_atUnif]

/-- Every actual prime-ideal coefficient is the corresponding finite-idele value. -/
theorem discriminant23ClassWeight_prime_eq_finiteIdeleCharacter (k : ℕ)
    (v : FinPlace F23) :
    discriminant23ClassWeight k v.asIdeal =
      (discriminant23FiniteIdeleCharacter (locIdele v (uniformizer v)) : ℂ) ^ k := by
  rw [discriminant23ClassWeight_prime_eq_circleCharacter,
    discriminant23FiniteIdeleCharacter_atUnif]

/-- The already proved Euler product retains its exact local coefficients. -/
theorem discriminant23ClassSeries_hasProd_finiteIdeleCharacter (k : ℕ)
    {w : ℂ} (hw : 1 < w.re) :
    HasProd
      (fun v : FinPlace F23 ↦
        (1 - (discriminant23FiniteIdeleCharacter (locIdele v (uniformizer v)) : ℂ) ^ k *
          (v.asIdeal.absNorm : ℂ) ^ (-w))⁻¹)
      (discriminant23ClassSeries k w) := by
  refine (discriminant23ClassSeries_hasProd_circleCharacter k hw).congr_fun ?_
  intro v
  rw [discriminant23FiniteIdeleCharacter_atUnif]

end FieldTarget

end

