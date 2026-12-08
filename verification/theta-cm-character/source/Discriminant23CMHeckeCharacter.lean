import Discriminant23TopologicalCharacter
import Mathlib.NumberTheory.NumberField.CMField

/-!
# The actual discriminant-23 character in the upstream CM Hecke interface

The existing quadratic-degree and totally-complex theorems establish that
the project's actual quadratic subfield is CM.  Its CM type reuses the same
number-field structure and chosen infinite-place embeddings already used by
the continuous adelic character.  Thus that character now inhabits the exact
upstream `HeckeChar` type, with no change to its finite part, coefficients,
or Euler product.

Conjugation of ideal classes has not yet been identified with inversion here.
That arithmetic identity remains the input needed for the anticyclotomic
base-change recovery theorem in `ThetaClassCharacterBridge`.
-/

noncomputable section

namespace FieldTarget

open scoped NumberField BigOperators nonZeroDivisors
open NumberField IsDedekindDomain ClassFieldTheory
open DedekindZetaZeroFree.AbelianQuotient

local notation "F23" => (discriminant23QuadraticSubfield : Type)

/-- The actual quadratic subfield is a CM field over its rational real subfield.
Both arithmetic inputs were proved for this field in the original sources. -/
theorem discriminant23Quadratic_isCMField : IsCMField F23 := by
  have : IsTotallyComplex F23 := discriminant23_quadratic_totallyComplex
  have : Algebra.IsQuadraticExtension ℚ F23 := ⟨discriminant23QuadraticSubfield_finrank⟩
  exact IsCMField.ofCMExtension ℚ F23

/-- Supply the CM-field proof while retaining the already chosen number-field
structure and infinite-place embeddings. -/
@[instance_reducible]
def discriminant23CMType : CMType F23 where
  toNumberField := inferInstance
  toIsCMField := discriminant23Quadratic_isCMField
  toPlaceEmbedding := inferInstance

attribute [local instance] discriminant23CMType

/-- The continuous discriminant-23 character, now in the original upstream
Hecke-character subtype.  Its rational-point condition is the proved one. -/
def discriminant23HeckeChar : HeckeChar F23 :=
  ⟨discriminant23ContinuousFullIdeleCharacter,
    discriminant23ContinuousFullIdeleCharacter_trivialOnRat⟩

theorem discriminant23HeckeChar_val :
    discriminant23HeckeChar.1 = discriminant23ContinuousFullIdeleCharacter := rfl

/-- The upstream finite-part operation recovers exactly the existing
units-valued finite character on every finite idele. -/
theorem discriminant23HeckeChar_finPart :
    discriminant23HeckeChar.finPart = discriminant23FiniteIdeleUnitCharacter := by
  ext a : 1
  apply Units.ext
  change (discriminant23ContinuousFullIdeleCharacter (finIdeleIncl a) : ℂ) =
    (discriminant23FiniteIdeleCharacter a : ℂ)
  rw [discriminant23ContinuousFullIdeleCharacter_finIncl]

theorem discriminant23HeckeChar_cube (x : (𝔸 F23)ˣ) :
    discriminant23HeckeChar.1 x ^ 3 = 1 :=
  discriminant23ContinuousFullIdeleCharacter_cube x

/-- Weight zero is retained by the actual Hecke character's finite part. -/
theorem discriminant23HeckeChar_isHeckeOfType_zero :
    IsHeckeOfType discriminant23HeckeChar.finPart (fun _ ↦ (0 : ℤ)) := by
  rw [discriminant23HeckeChar_finPart]
  exact discriminant23FiniteIdeleUnitCharacter_isHeckeOfType_zero

theorem discriminant23HeckeChar_unramified (v : FinPlace F23) :
    CharUnramifiedAt discriminant23HeckeChar.finPart v := by
  rw [discriminant23HeckeChar_finPart]
  exact discriminant23FiniteIdeleUnitCharacter_unramified v

theorem discriminant23HeckeChar_atUnif (v : FinPlace F23) :
    discriminant23HeckeChar.atUnif v =
      (discriminant23FiniteIdeleUnitCharacter (locIdele v (uniformizer v)) : ℂ) := by
  change (discriminant23HeckeChar.finPart (locIdele v (uniformizer v)) : ℂ) = _
  rw [discriminant23HeckeChar_finPart]

/-- The original prime-ideal coefficient is the upstream uniformizer value. -/
theorem discriminant23HeckeChar_atUnif_eq_classWeight (v : FinPlace F23) :
    discriminant23HeckeChar.atUnif v = discriminant23ClassWeight 1 v.asIdeal := by
  rw [discriminant23HeckeChar_atUnif, discriminant23FiniteIdeleUnitCharacter_coe]
  simpa only [pow_one] using
    (discriminant23ClassWeight_prime_eq_finiteIdeleCharacter 1 v).symm

/-- The existing class series has its original Euler product expressed in
the exact upstream Hecke-character interface. -/
theorem discriminant23ClassSeries_hasProd_heckeChar (k : ℕ)
    {w : ℂ} (hw : 1 < w.re) :
    HasProd
      (fun v : FinPlace F23 ↦
        (1 - discriminant23HeckeChar.atUnif v ^ k *
          (v.asIdeal.absNorm : ℂ) ^ (-w))⁻¹)
      (discriminant23ClassSeries k w) := by
  simpa only [discriminant23HeckeChar_atUnif] using
    discriminant23ClassSeries_hasProd_unitCharacter k hw

end FieldTarget

end
