import DedekindDiscriminant23Integers
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic

namespace FieldTarget.MinimalCompositum

open IntermediateField

noncomputable section

abbrev Closure := AlgebraicClosure ℚ
abbrev Sextic := Discriminant23GaloisField
abbrev Quadratic := ↥discriminant23QuadraticSubfield
abbrev Cyclotomic := CyclotomicField 12 ℚ

def sexticEmbedding : Sextic →ₐ[ℚ] Closure := IsAlgClosed.lift
def cyclotomicEmbedding : Cyclotomic →ₐ[ℚ] Closure := IsAlgClosed.lift
def quadraticEmbedding : Quadratic →ₐ[ℚ] Closure := sexticEmbedding.comp discriminant23QuadraticSubfield.val

def sextic : IntermediateField ℚ Closure := sexticEmbedding.fieldRange
def cyclotomic : IntermediateField ℚ Closure := cyclotomicEmbedding.fieldRange
def quadratic : IntermediateField ℚ Closure := quadraticEmbedding.fieldRange

abbrev upperField := sextic ⊔ cyclotomic
abbrev lowerField := quadratic ⊔ cyclotomic
abbrev Upper := ↥upperField
abbrev Lower := ↥lowerField

theorem quadratic_le_sextic : quadratic ≤ sextic := by
  rintro _ ⟨x, rfl⟩
  exact ⟨(x : Sextic), rfl⟩

theorem lower_le_upper : lowerField ≤ upperField := sup_le_sup_right quadratic_le_sextic _

def sexticEquiv : Sextic ≃ₐ[ℚ] sextic := sexticEmbedding.equivFieldRange
def quadraticEquiv : Quadratic ≃ₐ[ℚ] quadratic := quadraticEmbedding.equivFieldRange
def cyclotomicEquiv : Cyclotomic ≃ₐ[ℚ] cyclotomic := cyclotomicEmbedding.equivFieldRange

instance sexticNumberField : NumberField ↥sextic :=
  { to_finiteDimensional := FiniteDimensional.of_injective sexticEquiv.symm.toLinearMap sexticEquiv.symm.injective }

instance cyclotomicNumberField : NumberField ↥cyclotomic :=
  { to_finiteDimensional := FiniteDimensional.of_injective cyclotomicEquiv.symm.toLinearMap cyclotomicEquiv.symm.injective }

instance quadraticNumberField : NumberField ↥quadratic :=
  { to_finiteDimensional := FiniteDimensional.of_injective quadraticEquiv.symm.toLinearMap quadraticEquiv.symm.injective }

instance upperNumberField : NumberField Upper :=
  { to_finiteDimensional := IntermediateField.finiteDimensional_sup sextic cyclotomic }

instance lowerNumberField : NumberField Lower :=
  { to_finiteDimensional := IntermediateField.finiteDimensional_sup quadratic cyclotomic }

instance sexticGalois : IsGalois ℚ ↥sextic := IsGalois.of_algEquiv sexticEquiv

instance cyclotomicCyclotomic : IsCyclotomicExtension {12} ℚ ↥cyclotomic := by
  let : NeZero ((12 : ℕ) : ℚ) := ⟨by norm_num⟩
  let : IsCyclotomicExtension {12} ℚ (CyclotomicField 12 ℚ) :=
    CyclotomicField.isCyclotomicExtension 12 ℚ
  exact IsCyclotomicExtension.equiv {12} ℚ (CyclotomicField 12 ℚ) cyclotomicEquiv

instance cyclotomicAbelian : IsAbelianGalois ℚ ↥cyclotomic :=
  IsCyclotomicExtension.isAbelianGalois {12} ℚ ↥cyclotomic

theorem quadratic_finrank : Module.finrank ℚ ↥quadratic = 2 :=
  quadraticEquiv.toLinearEquiv.finrank_eq.symm.trans discriminant23QuadraticSubfield_finrank

instance quadraticAbelian : IsAbelianGalois ℚ ↥quadratic := by
  let : Algebra.IsQuadraticExtension ℚ ↥quadratic := ⟨quadratic_finrank⟩
  let : IsCyclic (↥quadratic ≃ₐ[ℚ] ↥quadratic) := by
    let : Fact (Nat.Prime 2) := ⟨by decide⟩
    apply isCyclic_of_prime_card (p := 2)
    rw [IsGalois.card_aut_eq_finrank, quadratic_finrank]
  exact IsAbelianGalois.of_isCyclic ℚ ↥quadratic

instance upperGalois : IsGalois ℚ Upper :=
  { to_isSeparable := inferInstance, to_normal := inferInstance }

instance lowerAbelian : IsAbelianGalois ℚ Lower := inferInstanceAs (IsAbelianGalois ℚ ↥(quadratic ⊔ cyclotomic))

theorem sextic_finrank : Module.finrank ℚ ↥sextic = 6 :=
  sexticEquiv.toLinearEquiv.finrank_eq.symm.trans discriminant23_galois_field_finrank

theorem cyclotomic_finrank : Module.finrank ℚ ↥cyclotomic = 4 := by
  rw [IsCyclotomicExtension.finrank (n := 12) ↥cyclotomic (Polynomial.cyclotomic.irreducible_rat (by decide))]
  decide +kernel

theorem sextic_discr_abs : (NumberField.discr ↥sextic).natAbs = 23 ^ 3 := by
  rw [← NumberField.discr_eq_discr_of_algEquiv Sextic sexticEquiv]
  exact discriminant23_galois_discriminant_abs

theorem quadratic_discr : NumberField.discr ↥quadratic = -23 := by
  rw [← NumberField.discr_eq_discr_of_algEquiv Quadratic quadraticEquiv]
  exact discriminant23_quadratic_discriminant

theorem cyclotomic_discr_abs : (NumberField.discr ↥cyclotomic).natAbs = 144 := by
  rw [IsCyclotomicExtension.Rat.natAbs_discr 12 ↥cyclotomic]
  decide +kernel

def sexticInUpper : IntermediateField ℚ Upper := restrict (le_sup_left : sextic ≤ upperField)
def cyclotomicInUpper : IntermediateField ℚ Upper := restrict (le_sup_right : cyclotomic ≤ upperField)
def quadraticInLower : IntermediateField ℚ Lower := restrict (le_sup_left : quadratic ≤ lowerField)
def cyclotomicInLower : IntermediateField ℚ Lower := restrict (le_sup_right : cyclotomic ≤ lowerField)

def sexticInUpperEquiv : ↥sexticInUpper ≃ₐ[ℚ] sextic :=
  (liftAlgEquiv sexticInUpper).trans (equivOfEq (lift_restrict _))

def cyclotomicInUpperEquiv : ↥cyclotomicInUpper ≃ₐ[ℚ] cyclotomic :=
  (liftAlgEquiv cyclotomicInUpper).trans (equivOfEq (lift_restrict _))

def quadraticInLowerEquiv : ↥quadraticInLower ≃ₐ[ℚ] quadratic :=
  (liftAlgEquiv quadraticInLower).trans (equivOfEq (lift_restrict _))

def cyclotomicInLowerEquiv : ↥cyclotomicInLower ≃ₐ[ℚ] cyclotomic :=
  (liftAlgEquiv cyclotomicInLower).trans (equivOfEq (lift_restrict _))

theorem upper_sup : sexticInUpper ⊔ cyclotomicInUpper = ⊤ :=
  lift_injective _ (by simp [sexticInUpper, cyclotomicInUpper, lift_sup, lift_restrict, lift_top])

theorem lower_sup : quadraticInLower ⊔ cyclotomicInLower = ⊤ :=
  lift_injective _ (by simp [quadraticInLower, cyclotomicInLower, lift_sup, lift_restrict, lift_top])

theorem upper_coprime : IsCoprime (NumberField.discr ↥sexticInUpper) (NumberField.discr ↥cyclotomicInUpper) := by
  rw [Int.isCoprime_iff_nat_coprime,
    NumberField.discr_eq_discr_of_algEquiv _ sexticInUpperEquiv,
    NumberField.discr_eq_discr_of_algEquiv _ cyclotomicInUpperEquiv,
    sextic_discr_abs, cyclotomic_discr_abs]
  decide +kernel

theorem lower_coprime : IsCoprime (NumberField.discr ↥quadraticInLower) (NumberField.discr ↥cyclotomicInLower) := by
  rw [Int.isCoprime_iff_nat_coprime,
    NumberField.discr_eq_discr_of_algEquiv _ quadraticInLowerEquiv,
    NumberField.discr_eq_discr_of_algEquiv _ cyclotomicInLowerEquiv,
    quadratic_discr, cyclotomic_discr_abs]
  decide +kernel

instance sexticInUpperGalois : IsGalois ℚ ↥sexticInUpper := IsGalois.of_algEquiv sexticInUpperEquiv.symm
instance quadraticInLowerGalois : IsGalois ℚ ↥quadraticInLower := IsGalois.of_algEquiv quadraticInLowerEquiv.symm

theorem upper_linearDisjoint : sexticInUpper.LinearDisjoint ↥cyclotomicInUpper :=
  NumberField.linearDisjoint_of_isGalois_isCoprime_discr Upper _ _ upper_coprime

theorem lower_linearDisjoint : quadraticInLower.LinearDisjoint ↥cyclotomicInLower :=
  NumberField.linearDisjoint_of_isGalois_isCoprime_discr Lower _ _ lower_coprime

theorem upper_finrank : Module.finrank ℚ Upper = 24 := by
  have h := upper_linearDisjoint.finrank_sup
  rw [upper_sup, IntermediateField.finrank_top', sexticInUpperEquiv.toLinearEquiv.finrank_eq,
    cyclotomicInUpperEquiv.toLinearEquiv.finrank_eq, sextic_finrank, cyclotomic_finrank] at h
  exact h

theorem lower_finrank : Module.finrank ℚ Lower = 8 := by
  have h := lower_linearDisjoint.finrank_sup
  rw [lower_sup, IntermediateField.finrank_top', quadraticInLowerEquiv.toLinearEquiv.finrank_eq,
    cyclotomicInLowerEquiv.toLinearEquiv.finrank_eq, quadratic_finrank, cyclotomic_finrank] at h
  exact h

theorem upper_discr_abs : (NumberField.discr Upper).natAbs = 23 ^ 12 * 144 ^ 6 := by
  have h := NumberField.natAbs_discr_eq_natAbs_discr_pow_mul_natAbs_discr_pow Upper
    _ _ upper_linearDisjoint upper_sup
      (NumberField.isCoprime_differentIdeal_of_isCoprime_discr Upper upper_coprime)
  rw [NumberField.discr_eq_discr_of_algEquiv _ sexticInUpperEquiv,
    NumberField.discr_eq_discr_of_algEquiv _ cyclotomicInUpperEquiv,
    sexticInUpperEquiv.toLinearEquiv.finrank_eq, cyclotomicInUpperEquiv.toLinearEquiv.finrank_eq,
    sextic_discr_abs, cyclotomic_discr_abs, sextic_finrank, cyclotomic_finrank] at h
  rw [h, ← pow_mul]

theorem lower_discr_abs : (NumberField.discr Lower).natAbs = 23 ^ 4 * 144 ^ 2 := by
  have h := NumberField.natAbs_discr_eq_natAbs_discr_pow_mul_natAbs_discr_pow Lower
    _ _ lower_linearDisjoint lower_sup
      (NumberField.isCoprime_differentIdeal_of_isCoprime_discr Lower lower_coprime)
  rw [NumberField.discr_eq_discr_of_algEquiv _ quadraticInLowerEquiv,
    NumberField.discr_eq_discr_of_algEquiv _ cyclotomicInLowerEquiv,
    quadraticInLowerEquiv.toLinearEquiv.finrank_eq, cyclotomicInLowerEquiv.toLinearEquiv.finrank_eq,
    quadratic_discr, cyclotomic_discr_abs, quadratic_finrank, cyclotomic_finrank] at h
  exact h

#print axioms FieldTarget.MinimalCompositum.lower_le_upper
#print axioms FieldTarget.MinimalCompositum.upper_coprime
#print axioms FieldTarget.MinimalCompositum.lower_coprime
#print axioms FieldTarget.MinimalCompositum.upper_finrank
#print axioms FieldTarget.MinimalCompositum.lower_finrank
#print axioms FieldTarget.MinimalCompositum.upper_discr_abs
#print axioms FieldTarget.MinimalCompositum.lower_discr_abs

end
end FieldTarget.MinimalCompositum
