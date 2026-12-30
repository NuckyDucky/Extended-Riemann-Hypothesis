import OrbSixTurn29
import Mathlib.Logic.Function.Basic

namespace PrimeOrb.BudgetFlex29
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open PrimeOrb.Six29
noncomputable section

variable {w m x y z t d e k : ℕ} {M : ℤ}
variable (F : Faces w x y z t d e)

/-- Only the external arguments change. The six edge types remain fixed. -/
def pull (A B C D : Label m → Label w) : Faces m x y z t d e :=
  ⟨fun a => F.f₀ (A a), fun b => F.f₁ (B b),
   fun c => F.f₂ (C c), fun g => F.f₃ (D g)⟩

theorem pull_bounded (A B C D : Label m → Label w) (hf : F.Bounded M) :
    (pull F A B C D).Bounded M :=
  ⟨fun a => hf.1 (A a), fun b => hf.2.1 (B b),
   fun c => hf.2.2.1 (C c), fun g => hf.2.2.2 (D g)⟩

/-- Four arbitrary maps, including maps that lose information when m < w. -/
theorem encoded (h₀ : x+t+d ≤ m) (h₂ : y+z+d ≤ m)
    (h₁ : x+y+e ≤ m) (h₃ : z+t+e ≤ m) (small : min d e < k)
    (hm : 0 ≤ M) (hf : F.Bounded M) (A B C D : Label m → Label w) :
    ∃ h : ℕ, h ≤ 1 ∧ min d e+h ≤ k ∧ Fintype.card (Label (min d e) × Label h) ≤ 2^k ∧
      ∃ T : Label (min d e) × Label h → Term m,
        (∀ o, Height (T o) M) ∧
        ∀ a b c g, (∑ r, ∑ s, F.slice r s (A a) (B b) (C c) (D g)) =
          ∑ o, (T o).contract a b c g :=
  six_min (pull F A B C D) h₀ h₂ h₁ h₃ small hm (pull_bounded F A B C D hf)

/-- The same terms recover all original site values under four local embeddings. -/
def Represents (k : ℕ) (M : ℤ) (A B C D : Label w ↪ Label m) : Prop :=
  ∃ h : ℕ, h ≤ 1 ∧ min d e+h ≤ k ∧ Fintype.card (Label (min d e) × Label h) ≤ 2^k ∧
    ∃ T : Label (min d e) × Label h → Term m,
      (∀ o, Height (T o) M) ∧
      ∀ a b c g, (∑ r, ∑ s, F.slice r s a b c g) =
        ∑ o, (T o).contract (A a) (B b) (C c) (D g)

theorem embedded (h₀ : x+t+d ≤ m) (h₂ : y+z+d ≤ m)
    (h₁ : x+y+e ≤ m) (h₃ : z+t+e ≤ m) (small : min d e < k)
    (hm : 0 ≤ M) (hf : F.Bounded M) (A B C D : Label w ↪ Label m) :
    Represents F k M A B C D := by
  letI : Nonempty (Label w) := ⟨⟨0,Nat.two_pow_pos w⟩⟩
  obtain ⟨h,hh,hk,hc,T,ht,hs⟩ := encoded F h₀ h₂ h₁ h₃ small hm hf
    (Function.invFun A) (Function.invFun B) (Function.invFun C) (Function.invFun D)
  refine ⟨h,hh,hk,hc,T,ht,?_⟩
  intro a b c g
  simpa only [Function.leftInverse_invFun A.injective a,
    Function.leftInverse_invFun B.injective b, Function.leftInverse_invFun C.injective c,
    Function.leftInverse_invFun D.injective g] using hs (A a) (B b) (C c) (D g)

/-- Zero extension of the bit representation, preserving the natural value. -/
def widen (hw : w ≤ m) : Label w ↪ Label m where
  toFun a := ⟨a.val,a.isLt.trans_le (Nat.pow_le_pow_right (by decide) hw)⟩
  inj' := by
    intro a b hab
    exact Fin.ext (congrArg (fun z : Label m => z.val) hab)

theorem increased (hw : w ≤ m) (h₀ : x+t+d ≤ m) (h₂ : y+z+d ≤ m)
    (h₁ : x+y+e ≤ m) (h₃ : z+t+e ≤ m) (small : min d e < k)
    (hm : 0 ≤ M) (hf : F.Bounded M) :
    Represents F k M (widen hw) (widen hw) (widen hw) (widen hw) :=
  embedded F h₀ h₂ h₁ h₃ small hm hf (widen hw) (widen hw) (widen hw) (widen hw)

theorem load32 (h₀ : x+t+d ≤ 32*w) (h₂ : y+z+d ≤ 32*w)
    (h₁ : x+y+e ≤ 32*w) (h₃ : z+t+e ≤ 32*w) (small : min d e < k)
    (hm : 0 ≤ M) (hf : F.Bounded M) :
    ∃ A B C D : Label w ↪ Label (32*w), Represents F k M A B C D := by
  have hw : w ≤ 32*w := by omega
  exact ⟨widen hw,widen hw,widen hw,widen hw,increased F hw h₀ h₂ h₁ h₃ small hm hf⟩

#print axioms pull_bounded
#print axioms encoded
#print axioms embedded
#print axioms increased
#print axioms load32
end
end PrimeOrb.BudgetFlex29
