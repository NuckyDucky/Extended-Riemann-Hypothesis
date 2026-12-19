import HelixSlotPerm

/-! Count the ordered factors with a specified entry held fixed. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset ArithmeticFunction
variable {N d m t : ℕ}


variable {q : ℕ}

def headPart (q m a : ℕ) : Set (Fin (q+1) → ℕ) :=
  Fin.cons a '' assignments q (m/a)

theorem head_inj (a q : ℕ) : Function.Injective (fun v : Fin q → ℕ => (Fin.cons a v : Fin (q+1) → ℕ)) := by
  intro u v h
  funext i
  simpa using congrFun h (Fin.succ i)

theorem head_weight (a : ℕ) (v : Fin q → ℕ) : weight (Fin.cons a v) = a * weight v := by
  simp [weight,Fin.prod_univ_succ]

theorem head_part {a : ℕ} (ha : a ∈ m.divisors) :
    headPart q m a = {v ∈ assignments (q+1) m | v 0 = a} := by
  ext v
  constructor
  · rintro ⟨u,hu,rfl⟩
    refine ⟨?_,by simp⟩
    change weight u = m/a at hu
    change weight (Fin.cons a u) = m
    rw [head_weight,hu,Nat.mul_div_cancel' (Nat.mem_divisors.mp ha).1]
  · rintro ⟨hv,rfl⟩
    refine ⟨Fin.tail v,?_,Fin.cons_self_tail v⟩
    change weight v = m at hv
    have ht : v 0 * weight (Fin.tail v) = m := by
      rw [← head_weight,Fin.cons_self_tail,hv]
    change weight (Fin.tail v) = m/v 0
    rw [← ht, Nat.mul_div_cancel_left _ (Nat.pos_of_mem_divisors ha)]

theorem assignment_parts (q : ℕ) (hm : 0 < m) :
    assignments (q+1) m = ⋃ a ∈ (m.divisors : Set ℕ), headPart q m a := by
  ext v
  simp only [Set.mem_iUnion,mem_coe]
  constructor
  · intro hv
    have ha : v 0 ∈ m.divisors := by
      refine Nat.mem_divisors.mpr ⟨?_,hm.ne'⟩
      change weight v = m at hv
      rw [← hv]
      exact dvd_prod_of_mem v (mem_univ 0)
    exact ⟨v 0,ha,by rw [head_part ha];exact ⟨hv,rfl⟩⟩
  · rintro ⟨a,ha,h⟩
    rw [head_part ha] at h
    exact h.1

theorem assignment_count (q : ℕ) (hm : 0 < m) :
    (assignments q m).Finite ∧ ((assignments q m).ncard : ℤ) = floorCount q m := by
  induction q generalizing m with
  | zero =>
    by_cases h : m = 1
    · have he : assignments 0 m = {(fun _ => 1)} := by
        ext v
        simp [assignments,weight,h,Subsingleton.elim v (fun _ => 1)]
      rw [he]
      simp [floorCount,h]
    · have he : assignments 0 m = ∅ := by ext v;simp [assignments,weight,Ne.symm h]
      rw [he]
      simp [floorCount,h]
  | succ q ih =>
    have hf (a : ℕ) (ha : a ∈ (m.divisors : Set ℕ)) : (headPart q m a).Finite :=
      (ih (div_pos' ha)).1.image _
    have hs : (m.divisors : Set ℕ).PairwiseDisjoint (headPart q m) := by
      intro a ha b hb hn
      change Disjoint (headPart q m a) (headPart q m b)
      rw [head_part ha,head_part hb,Set.disjoint_left]
      exact fun _ h g => hn (h.2.symm.trans g.2)
    rw [assignment_parts q hm]
    refine ⟨m.divisors.finite_toSet.biUnion hf,?_⟩
    rw [m.divisors.finite_toSet.ncard_biUnion hf hs,finsum_mem_coe_finset,
      Nat.cast_sum,floorCount,← Nat.sum_div_divisors m (floorCount q)]
    apply sum_congr rfl
    intro a ha
    rw [headPart,Set.ncard_image_of_injective _ (head_inj a q)]
    exact (ih (div_pos' ha)).2

#print axioms head_part
#print axioms assignment_count
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
