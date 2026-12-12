import Discriminant23ClassConjugation
import Lib.General.Groups.ArtinDefs

/-!
# Anticyclotomic compatibility of the actual discriminant-23 character

The arithmetic conjugation theorem identifies the class of every conjugate
prime with the inverse original class.  Unramifiedness extends that identity
from the chosen uniformizers to all local ideles, and continuity extends it
to all finite ideles.  Projection then gives the identity for the already
constructed full Hecke character.

The resulting character of norm-one ideles has the original Hecke character
as its exact upstream base change.  The chosen divisor, class character,
finite part, and Euler coefficients are unchanged.  No conjugation identity
is supplied as an additional hypothesis.
-/

noncomputable section

namespace FieldTarget

open scoped NumberField BigOperators nonZeroDivisors
open NumberField IsDedekindDomain ClassFieldTheory
open DedekindZetaZeroFree.AbelianQuotient

local notation "F23" => (discriminant23QuadraticSubfield : Type)

attribute [local instance] discriminant23CMType

/-- The local valuation calculation for the existing unramified character.
This is the elementary calculation used by the pinned upstream
`CharUnramifiedAt.apply_locIdele_eq_zpow`; keeping it here avoids importing
the analytic continuation modules just to obtain this local identity. -/
private theorem discriminant23FiniteIdeleUnitCharacter_locIdele_eq_zpow
    (v : FinPlace F23) (x : (LocField v)ˣ) :
    discriminant23FiniteIdeleUnitCharacter (locIdele v x) =
      discriminant23FiniteIdeleUnitCharacter (locIdele v (uniformizer v)) ^
        (-(Valued.v x.1).log) := by
  simpa [← div_eq_one] using
    discriminant23FiniteIdeleUnitCharacter_unramified v
      (x * uniformizer v ^ (Valued.v x.1).log)
      (by simp [-WithZero.inv_exp, WithZero.exp_neg])

/-- Conjugate prime ideals give inverse values for the actual character at
the already chosen uniformizers. -/
theorem discriminant23FiniteIdeleUnitCharacter_atUnif_star (v : FinPlace F23) :
    discriminant23FiniteIdeleUnitCharacter
        (locIdele (star v) (uniformizer (star v))) =
      (discriminant23FiniteIdeleUnitCharacter (locIdele v (uniformizer v)))⁻¹ := by
  change Circle.toUnits (discriminant23FiniteIdeleCharacter
      (locIdele (star v) (uniformizer (star v)))) =
    (Circle.toUnits
      (discriminant23FiniteIdeleCharacter (locIdele v (uniformizer v))))⁻¹
  rw [discriminant23FiniteIdeleCharacter_atUnif,
    discriminant23FiniteIdeleCharacter_atUnif,
    discriminant23PrimeClass_star, map_inv, map_inv]

/-- The completion map induced by CM conjugation preserves valuations.
Unramifiedness therefore promotes the uniformizer identity to every local
idele, without identifying independently chosen uniformizers themselves. -/
theorem discriminant23FiniteIdeleUnitCharacter_star_locIdele
    (v : FinPlace F23) (x : (LocField v)ˣ) :
    discriminant23FiniteIdeleUnitCharacter (star (locIdele v x)) =
      (discriminant23FiniteIdeleUnitCharacter (locIdele v x))⁻¹ := by
  have hv :
      Valued.v ((x.map (conjLoc (u := v) (w := star v) rfl).1 :
        (LocField (star v))ˣ) : LocField (star v)) = Valued.v (x : LocField v) := by
    change Valued.v (conjLoc (u := v) (w := star v) rfl (x : LocField v)) =
      Valued.v (x : LocField v)
    exact v_conjLoc (u := v) (w := star v) rfl (x : LocField v)
  rw [star_locIdele,
    discriminant23FiniteIdeleUnitCharacter_locIdele_eq_zpow (star v)
      (x.map (conjLoc (u := v) (w := star v) rfl).1),
    discriminant23FiniteIdeleUnitCharacter_locIdele_eq_zpow v x,
    discriminant23FiniteIdeleUnitCharacter_atUnif_star, hv, inv_zpow]

theorem discriminant23FiniteIdeleCharacter_star_locIdele
    (v : FinPlace F23) (x : (LocField v)ˣ) :
    discriminant23FiniteIdeleCharacter (star (locIdele v x)) =
      (discriminant23FiniteIdeleCharacter (locIdele v x))⁻¹ := by
  apply Circle.ext
  exact congrArg (fun z : ℂˣ ↦ (z : ℂ))
    (discriminant23FiniteIdeleUnitCharacter_star_locIdele v x)

/-- The actual continuous finite-idele character is anticyclotomic.  The
closed subgroup on which the identity holds contains every local idele. -/
theorem discriminant23FiniteIdeleCharacter_star (a : (𝔸f F23)ˣ) :
    discriminant23FiniteIdeleCharacter (star a) =
      (discriminant23FiniteIdeleCharacter a)⁻¹ := by
  let H : Subgroup ((𝔸f F23)ˣ) := {
    carrier := {a | discriminant23FiniteIdeleCharacter (star a) =
      (discriminant23FiniteIdeleCharacter a)⁻¹}
    one_mem' := by
      change discriminant23FiniteIdeleCharacter (star (1 : (𝔸f F23)ˣ)) =
        (discriminant23FiniteIdeleCharacter 1)⁻¹
      simp only [star_one, map_one, inv_one]
    mul_mem' := by
      intro a b ha hb
      change discriminant23FiniteIdeleCharacter (star a) =
        (discriminant23FiniteIdeleCharacter a)⁻¹ at ha
      change discriminant23FiniteIdeleCharacter (star b) =
        (discriminant23FiniteIdeleCharacter b)⁻¹ at hb
      change discriminant23FiniteIdeleCharacter (star (a * b)) =
        (discriminant23FiniteIdeleCharacter (a * b))⁻¹
      simp only [star_mul, map_mul, ha, hb, mul_inv_rev]
    inv_mem' := by
      intro a ha
      change discriminant23FiniteIdeleCharacter (star a) =
        (discriminant23FiniteIdeleCharacter a)⁻¹ at ha
      change discriminant23FiniteIdeleCharacter (star a⁻¹) =
        (discriminant23FiniteIdeleCharacter a⁻¹)⁻¹
      simp only [star_inv, map_inv, ha]
  }
  have hclosed : IsClosed H.carrier :=
    isClosed_eq
      (discriminant23FiniteIdeleCharacter_continuous.comp continuous_star)
      discriminant23FiniteIdeleCharacter_continuous.inv
  change a ∈ H
  apply mem_of_locIdele_mem (H := H) hclosed
  intro v
  exact discriminant23FiniteIdeleCharacter_star_locIdele v (ideleAt v a)

/-- The existing finite projection commutes with the actual product
involution on the full ideles. -/
theorem discriminant23FullIdeleFiniteProjection_star (x : (𝔸 F23)ˣ) :
    discriminant23FullIdeleFiniteProjection (star x) =
      star (discriminant23FullIdeleFiniteProjection x) := Units.ext rfl

theorem discriminant23ContinuousFullIdeleCharacter_star (x : (𝔸 F23)ˣ) :
    discriminant23ContinuousFullIdeleCharacter (star x) =
      (discriminant23ContinuousFullIdeleCharacter x)⁻¹ := by
  change discriminant23FiniteIdeleCharacter
      (discriminant23FullIdeleFiniteProjection (star x)) =
    (discriminant23FiniteIdeleCharacter
      (discriminant23FullIdeleFiniteProjection x))⁻¹
  rw [discriminant23FullIdeleFiniteProjection_star,
    discriminant23FiniteIdeleCharacter_star]

/-- Anticyclotomic compatibility is proved for the exact previously defined
Hecke character, with no additional arithmetic or analytic hypothesis. -/
theorem discriminant23HeckeChar_isAnticyclotomic :
    ERH.ThetaCharacterBridge.IsAnticyclotomic discriminant23HeckeChar := by
  intro x
  exact discriminant23ContinuousFullIdeleCharacter_star x

/-- Restrict the square of the original Hecke character to norm-one ideles,
using the unchanged upstream construction. -/
def discriminant23AutChar : AutChar F23 :=
  ERH.ThetaCharacterBridge.cubicAutChar discriminant23HeckeChar

/-- The actual upstream base change recovers the original Hecke character. -/
theorem discriminant23AutChar_baseChange :
    discriminant23AutChar.baseChange = discriminant23HeckeChar :=
  ERH.ThetaCharacterBridge.baseChange_cubicAutChar discriminant23HeckeChar
    discriminant23HeckeChar_isAnticyclotomic discriminant23HeckeChar_cube

theorem discriminant23AutChar_baseChange_finPart :
    discriminant23AutChar.baseChange.finPart = discriminant23FiniteIdeleUnitCharacter := by
  rw [discriminant23AutChar_baseChange, discriminant23HeckeChar_finPart]

/-- Every prime coefficient of the existing class series is recovered. -/
theorem discriminant23AutChar_baseChange_atUnif (v : FinPlace F23) :
    discriminant23AutChar.baseChange.atUnif v = discriminant23ClassWeight 1 v.asIdeal := by
  rw [discriminant23AutChar_baseChange, discriminant23HeckeChar_atUnif_eq_classWeight]

/-- The original Euler product, now through the concrete norm-one character's
base change on exactly the original convergence domain. -/
theorem discriminant23ClassSeries_hasProd_autChar (k : ℕ)
    {w : ℂ} (hw : 1 < w.re) :
    HasProd
      (fun v : FinPlace F23 ↦
        (1 - discriminant23AutChar.baseChange.atUnif v ^ k *
          (v.asIdeal.absNorm : ℂ) ^ (-w))⁻¹)
      (discriminant23ClassSeries k w) := by
  rw [discriminant23AutChar_baseChange]
  exact discriminant23ClassSeries_hasProd_heckeChar k hw

end FieldTarget

end
