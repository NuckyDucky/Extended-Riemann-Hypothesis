import OrbParity29
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace PrimeOrb.Scale29
open PrimeOrb.Six29
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open Finset
noncomputable section

variable {J w k r x y D : ℕ} {M : ℤ}

/-- The quotient is also a valid modulus once it exceeds the original residue. -/
theorem quotient_mod (hs : w%J < w/J) : w%(w/J) = w%J := by
  apply Nat.mod_eq_iff.mpr
  refine Or.inr ⟨hs,J,?_⟩
  rw [Nat.add_comm, Nat.mod_add_div']

theorem scale (hj : 0 < J) (hw : J*J ≤ w) (hk : k = w/J) (hr : r = w%k) :
    0 < k ∧ r = w%J ∧ r < J ∧ r+r%2 ≤ J-J%2 ∧ r+r%2 ≤ J ∧
      (J%2 = 1 → r+r%2 ≤ J-1) := by
  have hq : J ≤ w/J := (Nat.le_div_iff_mul_le hj).mpr hw
  have hl := Nat.mod_lt w hj
  have he : r = w%J := by
    rw [hr,hk]
    exact quotient_mod (hl.trans_le hq)
  omega

theorem single (F : Faces w x y x y r r) (hj : 0 < J) (hw : J*J ≤ w)
    (hk : k = w/J) (hr : r = w%k) (load : x+y+r ≤ w)
    (hm : 0 ≤ M) (hf : F.Bounded M) :
    2^(r+r%2) ≤ (2:ℕ)^(J-J%2) ∧ Parity29.Expansion F M (r%2) :=
  ⟨Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (scale hj hw hk hr).2.2.2.1,
    Parity29.parity F load hm hf⟩

variable {I : Type*} [Fintype I]

theorem count (hj : 0 < J) (hw : J*J ≤ w) (hk : k = w/J) (hr : r = w%k)
    (hc : Fintype.card I ≤ 2^D) :
    Fintype.card (I × Fin (2^(r+r%2))) ≤ 2^(D+(J-J%2)) := by
  rw [Fintype.card_prod,Fintype.card_fin,pow_add (2 : ℕ) D (J-J%2)]
  exact Nat.mul_le_mul hc (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (scale hj hw hk hr).2.2.2.1)

/-- Common residual width, varying side widths. Each leaf can have its own
four inputs and additive evaluation map, chosen after the family of terms. -/
theorem family {X Y : I → ℕ} (F : ∀ i, Faces w (X i) (Y i) (X i) (Y i) r r)
    (hj : 0 < J) (hw : J*J ≤ w) (hk : k = w/J) (hr : r = w%k)
    (hc : Fintype.card I ≤ 2^D) (load : ∀ i, X i+Y i+r ≤ w)
    (hm : 0 ≤ M) (hf : ∀ i, (F i).Bounded M) :
    Fintype.card (I × Fin (2^(r+r%2))) ≤ 2^(D+(J-J%2)) ∧
    ∃ T : I × Fin (2^(r+r%2)) → Term w,
      (∀ o, Height (T o) M) ∧
      ∀ (A : Type) [AddCommMonoid A] (f : I → ℤ →+ A) (a b c g : I → Label w),
        (∑ i, f i (∑ l, ∑ s, (F i).slice l s (a i) (b i) (c i) (g i))) =
          ∑ o, f o.1 ((T o).contract (a o.1) (b o.1) (c o.1) (g o.1)) := by
  have he (i : I) : Parity29.Expansion (F i) M (r%2) :=
    Parity29.parity (F i) (load i) hm (hf i)
  unfold Parity29.Expansion at he
  choose T hT using he
  refine ⟨Scale29.count hj hw hk hr hc,fun o => T o.1 o.2,fun o => (hT o.1).1 o.2,?_⟩
  intro A inst f a b c g
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [(hT i).2, map_sum]

#print axioms quotient_mod
#print axioms scale
#print axioms single
#print axioms count
#print axioms family
end
end PrimeOrb.Scale29
