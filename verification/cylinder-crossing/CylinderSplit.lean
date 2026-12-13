import CylinderCollision

/-!
# Remove one bit at each site of a full rectangle

Given any four embeddings of the smaller alphabet, the restricted
product is the sum of four smaller products. Only two hidden indices
carry the extra bit. Reflection lets us choose either pair of edges.
-/
noncomputable section
open Finset Filter
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open scoped Classical

namespace FieldTarget.CylinderTest
open AxisTables


variable {w : ℕ}

def digit (w : ℕ) : Bool × Label w ≃ Label (w+1) :=
  Fintype.equivOfCardEq (by simp [Label,pow_succ,Nat.mul_comm])

abbrev Two := Bool × Bool
abbrev Site (w : ℕ) := Label w → Label (w+1)

theorem split_left (t : Term (w+1)) (ht : Binary t) (hu : 0 < t.u)
    (A B C D : Site w) :
    ∃ z : Two → Term w, (∀ i, Binary (z i)) ∧
      ∀ a b c d, t.contract (A a) (B b) (C c) (D d) =
        ∑ i, (z i).contract a b c d := by
  obtain ⟨u,v,h,t₁,t₂,t₃,t₄,e⟩ := t
  cases u with
  | zero => exact (Nat.lt_irrefl 0 hu).elim
  | succ u =>
    let lower (T : Table (w+1) (u+1) v) (F : Site w) (j : Bool) : Table w u v :=
      fun a i x => T (F a) (digit u (j,i)) x
    let z (j : Two) : Term w :=
      ⟨u,v,by omega,lower t₁ A j.1,lower t₂ B j.1,lower t₃ C j.2,lower t₄ D j.2,e⟩
    refine ⟨z,fun j => ?_,?_⟩
    · exact ⟨fun _ _ _ => ht.1 _ _ _, fun _ _ _ => ht.2.1 _ _ _,
        fun _ _ _ => ht.2.2.1 _ _ _, fun _ _ _ => ht.2.2.2 _ _ _⟩
    intro a b c d
    let P (i j : Label (u+1)) := ∑ x, ∑ y,
      t₁ (A a) i y * t₂ (B b) i x * t₃ (C c) j x * t₄ (D d) j y
    change (∑ i, ∑ j, P i j) = _
    rw [← (digit u).sum_comp (fun i => ∑ j, P i j),Fintype.sum_prod_type,
      Fintype.sum_prod_type (f := fun i => (z i).contract a b c d)]
    refine sum_congr rfl fun p _ => ?_
    simp_rw [← (digit u).sum_comp (P (digit u (p,_)))]
    simp only [Fintype.sum_prod_type]
    rw [sum_comm]
    rfl

theorem split_table (t : Term (w+1)) (ht : Ordinary t) (A B C D : Site w) :
    ∃ z : Two → Term w, (∀ i, Binary (z i)) ∧
      ∀ a b c d, t.contract (A a) (B b) (C c) (D d) =
        ∑ i, (z i).contract a b c d := by
  by_cases hu : 0 < t.u
  · exact split_left t (ordinary_binary ht) hu _ _ _ _
  have hv : 0 < t.v := by have := ht.1; omega
  obtain ⟨z,hz,eq⟩ := split_left (CylinderShop.flip t)
    (CylinderShop.flip_binary (ordinary_binary ht)) hv A D C B
  refine ⟨fun i => CylinderShop.flip (z i),fun i => CylinderShop.flip_binary (hz i),?_⟩
  intro a b c d
  have e := eq a d c b
  rw [CylinderShop.flip_eq] at e
  simpa only [CylinderShop.flip_eq] using e

end FieldTarget.CylinderTest
end

#print axioms FieldTarget.CylinderTest.split_left
#print axioms FieldTarget.CylinderTest.split_table
