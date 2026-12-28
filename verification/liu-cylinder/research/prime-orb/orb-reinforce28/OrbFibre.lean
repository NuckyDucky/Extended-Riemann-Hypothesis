module
public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.Logic.Equiv.Sum
public import Mathlib.Tactic.Choose
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! ## What a known prefix leaves to transmit

A surjective additive homomorphism has equal fibres. Separate one
coordinate in the kernel without assuming a homomorphic section.
The alphabet bound below is necessary even when the sender sees a
richer sample space than the source, provided the source is onto.
-/
@[expose] public section
noncomputable section
namespace PrimeOrb.Fibre
open Real
variable {A B D E : Type}

def split (p : A → B) (e : ∀ b, {x // p x = b} ≃ D) : A ≃ B × D :=
  (Equiv.sigmaFiberEquiv p).symm.trans (Equiv.sigmaEquivProdOfEquiv e)

theorem fst (p : A → B) (e : ∀ b, {x // p x = b} ≃ D) (x : A) :
    (split p e x).1 = p x := rfl

theorem exact_size [Finite A] [Finite B] [Finite D] (s : A ≃ B × D) :
    Nat.card A = Nat.card B * Nat.card D := by
  rw [Nat.card_congr s,Nat.card_prod]

theorem log_size [Finite A] [Finite B] [Finite D] [Nonempty B] [Nonempty D]
    (s : A ≃ B × D) :
    log (Nat.card A) = log (Nat.card B) + log (Nat.card D) := by
  have b : 0 < (Nat.card B:ℝ) := by exact_mod_cast (Nat.card_pos (α:=B))
  have d : 0 < (Nat.card D:ℝ) := by exact_mod_cast (Nat.card_pos (α:=D))
  rw [exact_size s,Nat.cast_mul,log_mul b.ne' d.ne']

theorem necessary [Nonempty B] (s : A ≃ B × D) {z : E → A} (onto : Function.Surjective z)
    {W : Type} [Finite W] (msg : E → W)
    (ok : ∀ x y, (s (z x)).1 = (s (z y)).1 → msg x = msg y → z x = z y) :
    Nat.card D ≤ Nat.card W := by
  obtain ⟨b⟩ := ‹Nonempty B›
  have h (d : D) : ∃ x, s (z x) = (b,d) := (s.surjective.comp onto) _
  choose x hx using h
  have inj : Function.Injective (msg ∘ x) := by
    intro d d' e
    have eq := ok (x d) (x d') (by rw [hx,hx]) e
    have both := congrArg s eq
    rw [hx,hx] at both
    exact congrArg Prod.snd both
  exact Nat.card_le_card_of_injective _ inj

section
variable [AddGroup A] [AddGroup B] (p : A →+ B)

def residual (hp : Function.Surjective p) : A ≃ B × p.ker :=
  split p (fun b => AddMonoidHom.fiberEquivKerOfSurjective hp b)

theorem first (hp : Function.Surjective p) (x : A) :
    (residual p hp x).1 = p x := rfl

end
#print axioms fst
#print axioms log_size
#print axioms necessary
#print axioms first
end PrimeOrb.Fibre
