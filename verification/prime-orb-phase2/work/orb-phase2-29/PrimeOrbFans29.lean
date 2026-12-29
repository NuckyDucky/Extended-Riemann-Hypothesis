import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# A corner count for two injections

A point has two multiplicities from the two coordinate projections
sharing a fixed site. The sum of their products counts triples.
Injectivity across the opposite pair bounds this count by n³.
-/
namespace PrimeOrb.Fans
open Finset
open scoped Classical
noncomputable section
variable {X I : Type} [Fintype X] [Fintype I]

def degree (u v : X → I) (x : X) : ℕ :=
  (univ.filter fun y => (u y,v y) = (u x,v x)).card

omit [Fintype I] in
theorem degree_swap (u v : X → I) (x : X) :
    degree u v x = degree v u x := by
  simp only [degree, Prod.mk.injEq, and_comm]

omit [Fintype I] in
theorem degree_pos (u v : X → I) (x : X) : 0 < degree u v x := by
  exact card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩

omit [Fintype I] in
theorem degree_sum (u v : X → I) (x : X) :
    degree u v x = ∑ y, if (u y,v y) = (u x,v x) then 1 else 0 := by
  rw [← sum_filter]
  simp [degree]

omit [Fintype I] in
theorem corner (u v w : X → I) (hw : Function.Injective fun x => (v x,w x))
    (y z : X) :
    (∑ x, (if (u y,v y) = (u x,v x) then 1 else 0) *
      (if (u z,w z) = (u x,w x) then 1 else 0) : ℕ) ≤
    if u z = u y then 1 else 0 := by
  by_cases h : ∃ x, (u y,v y) = (u x,v x) ∧ (u z,w z) = (u x,w x)
  · obtain ⟨x,r,s⟩ := h
    rw [sum_eq_single_of_mem x (mem_univ _)]
    · have he : u z = u y := (congrArg Prod.fst s).trans (congrArg Prod.fst r).symm
      rw [ite_eq_left r,ite_eq_left s,ite_eq_left he,one_mul]
    · intro a _ ne
      by_cases p : (u y,v y) = (u a,v a)
      · have q : (u z,w z) ≠ (u a,w a) := by
          intro q
          have vax : v a = v x := congrArg Prod.snd (p.symm.trans r)
          have wax : w a = w x := congrArg Prod.snd (q.symm.trans s)
          exact ne (hw (show (v a,w a) = (v x,w x) from Prod.ext vax wax))
        rw [ite_eq_right q,mul_zero]
      · rw [ite_eq_right p,zero_mul]
  · refine le_trans (b := 0) ?_ (Nat.zero_le _)
    rw [Nat.le_zero]
    refine sum_eq_zero fun x _ => ?_
    by_cases p : (u y,v y) = (u x,v x)
    · rw [ite_eq_right (show (u z,w z) ≠ (u x,w x) from fun q => h ⟨x,p,q⟩),mul_zero]
    · rw [ite_eq_right p,zero_mul]

theorem uniform (α : X ≃ I × I) (y : X) :
    (∑ z, if (α z).1 = (α y).1 then 1 else 0 : ℕ) = Fintype.card I := by
  rw [α.sum_comp (fun a : I × I => if a.1 = (α y).1 then (1 : ℕ) else 0)]
  rw [Fintype.sum_prod_type]
  rw [sum_eq_single_of_mem (α y).1 (mem_univ _)]
  · simp
  · intro i _ hi
    simp [hi]

theorem fan (α β : X ≃ I × I) :
    ∑ x, degree (fun y => (α y).1) (fun y => (β y).1) x *
      degree (fun y => (α y).1) (fun y => (β y).2) x ≤ (Fintype.card I)^3 := by
  let u := fun x => (α x).1
  let v := fun x => (β x).1
  let w := fun x => (β x).2
  have hw : Function.Injective fun x => (v x,w x) := β.injective
  change ∑ x, degree u v x * degree u w x ≤ _
  simp_rw [degree_sum, sum_mul, mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ y, ∑ z, if u z = u y then 1 else 0 := by
      refine sum_le_sum fun y _ => ?_
      rw [sum_comm]
      exact sum_le_sum fun z _ => corner u v w hw y z
    _ = (Fintype.card I)^3 := by
      have uniform' (y : X) : (∑ z, if u z = u y then 1 else 0 : ℕ) =
          Fintype.card I := uniform α y
      simp only [uniform', sum_const, card_univ, smul_eq_mul, Fintype.card_congr α,
        Fintype.card_prod]
      ring

end
end PrimeOrb.Fans

#print axioms PrimeOrb.Fans.corner
#print axioms PrimeOrb.Fans.fan
