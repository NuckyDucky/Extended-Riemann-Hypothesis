import Lib.ClassField.HeckeCharacter.CharacterDefs

/-!
# Cubic class characters as inputs to the upstream unitary theta interface

This file uses the actual `HeckeChar`, `AutChar`, and `AutChar.baseChange`
definitions in the pinned `grh-compact` dependency.  Those names are global
there; the expanded `grh/` presentation places their counterparts in `New`.

An anticyclotomic Hecke character whose cube is one is recovered by base change
from the restriction of its square to norm-one ideles.  The construction and
the identities below require no zero-free or Riemann-hypothesis premise.

The cube condition allows the trivial character as well.  Nontriviality is
preserved when it is supplied.  Identifying a particular ideal-class character
with an adelic Hecke character remains a separate arithmetic adapter.
-/

noncomputable section

namespace ERH.ThetaCharacterBridge

variable {E : Type*} [Field E] [CMType E]

/-- Complex conjugation of ideles acts by inversion on the character values. -/
def IsAnticyclotomic (ψ : HeckeChar E) : Prop :=
  ∀ x : (𝔸 E)ˣ, ψ.1 (star x) = (ψ.1 x)⁻¹

/-- Restrict an actual upstream Hecke character to norm-one ideles.
Continuity and triviality on rational points are inherited from the character.
The continuity construction is the same one used upstream for `upsilonU1`. -/
def restrictToNormOne (ψ : HeckeChar E) : AutChar E :=
  ⟨ψ.1.comp ⟨Unitary.toUnits, Continuous.of_coeHom_comp (by fun_prop)⟩,
    fun _ hx ↦ ψ.2 _ hx⟩

@[simp] theorem restrictToNormOne_apply (ψ : HeckeChar E) (u : unitary (𝔸 E)) :
    (restrictToNormOne ψ).1 u = ψ.1 (Unitary.toUnits u) := rfl

/-- The norm-one point used by upstream base change is literally `x / star x`
when viewed as an idele. -/
theorem toUnits_divStar (x : (𝔸 E)ˣ) :
    Unitary.toUnits (divStar x) = x * (star x)⁻¹ :=
  Units.ext (coe_divStar x)

/-- Restriction followed by the upstream base-change operation squares an
anticyclotomic character. -/
theorem baseChange_restrictToNormOne (ψ : HeckeChar E)
    (hanti : IsAnticyclotomic ψ) :
    (restrictToNormOne ψ).baseChange = ψ ^ 2 := by
  ext x : 2
  change ψ.1 (Unitary.toUnits (divStar x)) = (ψ.1 x) ^ 2
  rw [toUnits_divStar, map_mul, map_inv, hanti x, inv_inv, pow_two]

/-- Squaring twice recovers an element whose cube is one. -/
theorem square_square_of_cube_eq_one {G : Type*} [Monoid G] (a : G)
    (hcube : a ^ 3 = 1) : (a ^ 2) ^ 2 = a := by
  calc
    (a ^ 2) ^ 2 = a ^ (2 * 2) := (pow_mul a 2 2).symm
    _ = a ^ 3 * a := pow_succ a 3
    _ = a := by rw [hcube, one_mul]

/-- A concrete upstream automorphic character, obtained from the square of ψ.
The definition itself does not need the order or conjugation hypotheses. -/
def cubicAutChar (ψ : HeckeChar E) : AutChar E :=
  restrictToNormOne (ψ ^ 2)

@[simp] theorem cubicAutChar_apply (ψ : HeckeChar E) (u : unitary (𝔸 E)) :
    (cubicAutChar ψ).1 u = (ψ.1 (Unitary.toUnits u)) ^ 2 := rfl

/-- The actual upstream base change recovers ψ.  Both hypotheses concern the
character itself; neither asserts nonvanishing of an L-function. -/
theorem baseChange_cubicAutChar (ψ : HeckeChar E)
    (hanti : IsAnticyclotomic ψ)
    (hcube : ∀ x : (𝔸 E)ˣ, (ψ.1 x) ^ 3 = 1) :
    (cubicAutChar ψ).baseChange = ψ := by
  ext x : 2
  change (ψ.1 (Unitary.toUnits (divStar x))) ^ 2 = ψ.1 x
  rw [toUnits_divStar, map_mul, map_inv, hanti x, inv_inv, ← pow_two]
  exact square_square_of_cube_eq_one (ψ.1 x) (hcube x)

/-- Recovery preserves the complete finite-idele character, not just its
values at a selected finite set of places. -/
theorem finPart_cubicAutChar (ψ : HeckeChar E)
    (hanti : IsAnticyclotomic ψ)
    (hcube : ∀ x : (𝔸 E)ˣ, (ψ.1 x) ^ 3 = 1) :
    (cubicAutChar ψ).baseChange.finPart = ψ.finPart :=
  congrArg HeckeChar.finPart (baseChange_cubicAutChar ψ hanti hcube)

/-- Every local uniformizer value used by the upstream Hecke interface is
preserved.  This is the reusable local-coefficient end of the adapter. -/
theorem atUnif_cubicAutChar (ψ : HeckeChar E)
    (hanti : IsAnticyclotomic ψ)
    (hcube : ∀ x : (𝔸 E)ˣ, (ψ.1 x) ^ 3 = 1) (w : FinPlace E) :
    (cubicAutChar ψ).baseChange.atUnif w = ψ.atUnif w :=
  congrArg (fun χ : HeckeChar E ↦ χ.atUnif w)
    (baseChange_cubicAutChar ψ hanti hcube)

/-- A nontrivial cubic input cannot disappear under this construction. -/
theorem cubicAutChar_ne_one (ψ : HeckeChar E)
    (hanti : IsAnticyclotomic ψ)
    (hcube : ∀ x : (𝔸 E)ˣ, (ψ.1 x) ^ 3 = 1) (hne : ψ ≠ 1) :
    cubicAutChar ψ ≠ 1 := by
  intro h
  apply hne
  calc
    ψ = (cubicAutChar ψ).baseChange := (baseChange_cubicAutChar ψ hanti hcube).symm
    _ = 1 := by rw [h, map_one]

#print IsAnticyclotomic
#print restrictToNormOne
#print cubicAutChar

#check @IsAnticyclotomic
#check @restrictToNormOne
#check @restrictToNormOne_apply
#check @toUnits_divStar
#check @baseChange_restrictToNormOne
#check @square_square_of_cube_eq_one
#check @cubicAutChar
#check @cubicAutChar_apply
#check @baseChange_cubicAutChar
#check @finPart_cubicAutChar
#check @atUnif_cubicAutChar
#check @cubicAutChar_ne_one

#print axioms IsAnticyclotomic
#print axioms restrictToNormOne
#print axioms restrictToNormOne_apply
#print axioms toUnits_divStar
#print axioms baseChange_restrictToNormOne
#print axioms square_square_of_cube_eq_one
#print axioms cubicAutChar
#print axioms cubicAutChar_apply
#print axioms baseChange_cubicAutChar
#print axioms finPart_cubicAutChar
#print axioms atUnif_cubicAutChar
#print axioms cubicAutChar_ne_one

end ERH.ThetaCharacterBridge

end
