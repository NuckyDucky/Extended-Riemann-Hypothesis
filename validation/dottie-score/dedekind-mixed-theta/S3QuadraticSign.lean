import S3PrimePowerHarvest
import DedekindDiscriminant23Quadratic
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.OrderOfElement

/-! Identify the even-subgroup indicator in the standard trace with the actual
quadratic subfield of the discriminant-`-23` splitting field. -/

namespace FieldTarget

local notation "G" => (Discriminant23GaloisField ≃ₐ[ℚ] Discriminant23GaloisField)
local notation "S3" => Equiv.Perm (Fin 3)

private theorem perm_cube_eq_one_iff_sign (g : S3) :
    g ^ 3 = 1 ↔ Equiv.Perm.sign g = 1 := by
  have h : ∀ x : S3, x ^ 3 = 1 ↔ Equiv.Perm.sign x = 1 := by decide +kernel
  exact h g

private theorem card_even_permutations :
    Nat.card {g : S3 // Equiv.Perm.sign g = 1} = 3 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

/-- Even permutations fix the actual embedded quadratic field, and conversely. -/
theorem discriminant23_sign_eq_one_iff_fixes_quadratic (g : G) :
    discriminant23PermutationSign g = 1 ↔
      g ∈ discriminant23QuadraticSubfield.fixingSubgroup := by
  let H : Subgroup G := discriminant23QuadraticSubfield.fixingSubgroup
  let E : Set G := {x | discriminant23PermutationSign x = 1}
  have hCardH : Nat.card H = 3 :=
    (IsGalois.card_fixingSubgroup_eq_finrank discriminant23QuadraticSubfield).trans
      discriminant23_relative_finrank
  have hSign (x : G) : x ∈ E ↔ Equiv.Perm.sign (discriminant23GaloisPermutation x) = 1 := by
    constructor
    · intro hx
      exact Units.ext hx
    · intro hx
      exact congrArg (fun u : ℤˣ ↦ (u : ℤ)) hx
  let e : E ≃ {x : S3 // Equiv.Perm.sign x = 1} :=
    Equiv.subtypeEquiv discriminant23GaloisPermutation.toEquiv hSign
  have hCardE : E.ncard = 3 := (Nat.card_congr e).trans card_even_permutations
  have hSub : (H : Set G) ⊆ E := by
    intro x hx
    let y : H := ⟨x, hx⟩
    have hy : y ^ 3 = 1 := by
      rw [← hCardH]
      exact pow_card_eq_one'
    have hx3 : x ^ 3 = 1 := congrArg (fun v : H ↦ (v : G)) hy
    have he3 : discriminant23GaloisPermutation x ^ 3 = 1 := by
      rw [← map_pow, hx3, map_one]
    exact (hSign x).mpr ((perm_cube_eq_one_iff_sign _).mp he3)
  have hEq : (H : Set G) = E :=
    Set.eq_of_subset_of_ncard_le hSub (hCardE.trans hCardH.symm).le
  change g ∈ E ↔ g ∈ (H : Set G)
  rw [hEq]

open scoped Classical in
/-- The trace expressed by identity and by fixing the embedded quadratic field. -/
theorem discriminant23_standardTrace_eq_quadratic_indicators (g : G) :
    discriminant23StandardTrace g =
      (3 : ℤ) * (if g = 1 then 1 else 0) -
        (if g ∈ discriminant23QuadraticSubfield.fixingSubgroup then 1 else 0) := by
  rw [discriminant23_standardTrace_eq_indicators]
  have h := discriminant23_sign_eq_one_iff_fixes_quadratic g
  by_cases hFix : g ∈ discriminant23QuadraticSubfield.fixingSubgroup
  · rw [ite_eq_left hFix, ite_eq_left (h.mpr hFix)]
  · rw [ite_eq_right hFix, ite_eq_right (mt h.mp hFix)]

#print axioms discriminant23_sign_eq_one_iff_fixes_quadratic
#print axioms discriminant23_standardTrace_eq_quadratic_indicators

end FieldTarget
