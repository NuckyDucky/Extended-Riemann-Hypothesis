import ThetaClassCharacterBridge
import DedekindDiscriminant23EulerProduct

/-!
# The existing discriminant-23 ideal-class character in the unit-circle interface

The coefficients here are the project's actual `discriminant23ClassCharacter`
and `discriminant23ClassWeight`, not a replacement character.  Their supplied
cube and faithfulness theorems give a Circle-valued character, the cubic
recovery identity, and the same Euler factors as the existing class series.

This supplies the ideal-class side of `ThetaClassCharacterBridge`.  It does not
assert that an adelic realization or its conjugation compatibility has already
been constructed.  In particular, class inversion in the algebraic recovery
identity below is not silently identified with complex conjugation of ideles.
-/

noncomputable section

namespace FieldTarget

open scoped NumberField BigOperators nonZeroDivisors
open NumberField IsDedekindDomain ClassFieldTheory
open DedekindZetaZeroFree.AbelianQuotient

local notation "F23" => (discriminant23QuadraticSubfield : Type)
local notation "C23" => ClassGroup (𝓞 F23)

/-- The already supplied faithful class character, with codomain restricted to
the unit circle using its proved cube identity. -/
def discriminant23CircleCharacter : C23 →* Circle where
  toFun g := ⟨discriminant23ClassCharacter g,
    Metric.mem_sphere_zero_iff_norm.mpr
      (Complex.norm_eq_one_of_pow_eq_one (discriminant23ClassCharacter_cube g)
        (by decide))⟩
  map_one' := Circle.ext (map_one discriminant23ClassCharacter)
  map_mul' g h := Circle.ext (map_mul discriminant23ClassCharacter g h)

@[simp] theorem coe_discriminant23CircleCharacter (g : C23) :
    (discriminant23CircleCharacter g : ℂ) = discriminant23ClassCharacter g := rfl

theorem discriminant23CircleCharacter_injective :
    Function.Injective discriminant23CircleCharacter := by
  intro g h heq
  apply discriminant23ClassCharacter_injective
  exact congrArg (fun z : Circle ↦ (z : ℂ)) heq

theorem discriminant23CircleCharacter_cube (g : C23) :
    discriminant23CircleCharacter g ^ 3 = 1 := by
  apply Circle.ext
  exact discriminant23ClassCharacter_cube g

/-- The inverse class has the complex-conjugate character value.  An adelic
adapter still has to prove that field conjugation induces this class inverse. -/
theorem discriminant23CircleCharacter_inv_coe (g : C23) :
    (discriminant23CircleCharacter g⁻¹ : ℂ) = star (discriminant23ClassCharacter g) := by
  rw [map_inv, Circle.coe_inv_eq_conj]
  rfl

/-- The exact cubic recovery calculation, instantiated with the actual class
character.  This is the finite-class counterpart of upstream base change. -/
theorem discriminant23CircleCharacter_recovery (g : C23) :
    discriminant23CircleCharacter (g / g⁻¹) ^ 2 = discriminant23CircleCharacter g := by
  rw [map_div, map_inv, div_eq_mul_inv, inv_inv, ← pow_two]
  exact ERH.ThetaCharacterBridge.square_square_of_cube_eq_one
    (discriminant23CircleCharacter g) (discriminant23CircleCharacter_cube g)

/-- Restricting the codomain changes none of the existing nonzero-ideal
coefficients, for any nonnegative power of the character. -/
theorem discriminant23ClassWeight_eq_circleCharacter (k : ℕ)
    (I : Ideal (𝓞 F23)) (hI : I ≠ ⊥) :
    discriminant23ClassWeight k I =
      (discriminant23CircleCharacter
        (ClassGroup.mk0 ⟨I, mem_nonZeroDivisors_of_ne_zero hI⟩) : ℂ) ^ k := by
  rw [discriminant23ClassWeight, dite_eq_left hI]
  rfl

/-- The actual prime-ideal coefficients agree with the Circle character on
the existing fractional-ideal class representative. -/
theorem discriminant23ClassWeight_prime_eq_circleCharacter (k : ℕ)
    (v : HeightOneSpectrum (𝓞 F23)) :
    discriminant23ClassWeight k v.asIdeal =
      (discriminant23CircleCharacter
        (ClassGroup.mk F23 (finitePrimeFractionalIdeal v)) : ℂ) ^ k := by
  rw [discriminant23ClassWeight, dite_eq_left v.ne_bot, ← ClassGroup.mk_mk0 F23]
  rfl

/-- The original class series has exactly the Euler product expressed through
the newly exposed Circle-valued character, on its proved convergence domain. -/
theorem discriminant23ClassSeries_hasProd_circleCharacter (k : ℕ)
    {w : ℂ} (hw : 1 < w.re) :
    HasProd
      (fun v : HeightOneSpectrum (𝓞 F23) ↦
        (1 - (discriminant23CircleCharacter
          (ClassGroup.mk F23 (finitePrimeFractionalIdeal v)) : ℂ) ^ k *
            (v.asIdeal.absNorm : ℂ) ^ (-w))⁻¹)
      (discriminant23ClassSeries k w) := by
  refine (discriminant23ClassSeries_hasProd k hw).congr_fun ?_
  intro v
  rw [discriminant23ClassWeight_prime_eq_circleCharacter]

#print discriminant23CircleCharacter

#check @discriminant23CircleCharacter
#check @coe_discriminant23CircleCharacter
#check @discriminant23CircleCharacter_injective
#check @discriminant23CircleCharacter_cube
#check @discriminant23CircleCharacter_inv_coe
#check @discriminant23CircleCharacter_recovery
#check @discriminant23ClassWeight_eq_circleCharacter
#check @discriminant23ClassWeight_prime_eq_circleCharacter
#check @discriminant23ClassSeries_hasProd_circleCharacter

#print axioms discriminant23CircleCharacter
#print axioms coe_discriminant23CircleCharacter
#print axioms discriminant23CircleCharacter_injective
#print axioms discriminant23CircleCharacter_cube
#print axioms discriminant23CircleCharacter_inv_coe
#print axioms discriminant23CircleCharacter_recovery
#print axioms discriminant23ClassWeight_eq_circleCharacter
#print axioms discriminant23ClassWeight_prime_eq_circleCharacter
#print axioms discriminant23ClassSeries_hasProd_circleCharacter

end FieldTarget

end
