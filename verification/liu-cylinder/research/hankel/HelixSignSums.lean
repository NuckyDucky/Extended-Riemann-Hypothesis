import HelixSignDivisors

/-! Nonzero sign classes have no multiplicity inside the divisor partitions. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset
variable {N : ℕ} {e : ℤ}

theorem residual_sum (d : ℕ) (hN : 0 < N) (he : e = 1 ∨ e = -1) :
    (subsetMarks d N (tone e)).ncard =
    ∑ t ∈ factorsOfSign N e, equalCount d (3*(N/t)) := by
  let S := factorsOfSign N e
  have hs (t : ℕ) (ht : t ∈ (S : Set ℕ)) :
      fixedClass d (N/t) t ⊆ subsetMarks d N (tone e) := by
    intro r hr
    rw [residual_union d hN he]
    exact Set.mem_iUnion.mpr ⟨t,Set.mem_iUnion.mpr ⟨ht,hr⟩⟩
  have hfin (t : ℕ) (ht : t ∈ (S : Set ℕ)) : (fixedClass d (N/t) t).Finite :=
    (finite_marks d hN).subset fun r hr => (hs t ht hr).1
  have hsep : (S : Set ℕ).PairwiseDisjoint (fun t => fixedClass d (N/t) t) := by
    intro i hi j hj hij
    apply Set.disjoint_left.mpr
    rintro r ⟨a,ha,hi'⟩ ⟨b,hb,hj'⟩
    obtain ⟨di,ei⟩ := mem_filter.mp (show i ∈ factorsOfSign N e from hi)
    obtain ⟨dj,ej⟩ := mem_filter.mp (show j ∈ factorsOfSign N e from hj)
    have heq := hi'.symm.trans hj'
    rw [ei,ej] at heq
    have hab : a = b := by rcases he with rfl|rfl <;> omega
    subst b
    have hp := div_pos' di
    apply hij
    apply Nat.eq_of_mul_eq_mul_left hp
    rw [Nat.div_mul_cancel (Nat.mem_divisors.mp di).1,← ha,hb,
      Nat.div_mul_cancel (Nat.mem_divisors.mp dj).1]
  rw [residual_union d hN he,S.finite_toSet.ncard_biUnion hfin hsep,finsum_mem_coe_finset]
  exact sum_congr rfl fun i hi => class_count i (div_pos' (mem_filter.mp hi).1)

theorem origin_sum (d : ℕ) (hN : 0 < N) (he : e = 1 ∨ e = -1) :
    (rawMarks d N (tone e)).ncard =
    ∑ t ∈ factorsOfSign N e, equalCount d (3*t) := by
  let S := factorsOfSign N e
  have ht' {i : ℕ} (hi : i ∈ (S : Set ℕ)) := mem_filter.mp
      (show i ∈ factorsOfSign N e from hi)
  have hs (t : ℕ) (ht : t ∈ (S : Set ℕ)) {r : Mark d} (hr : r ∈ startClass d (N/t) t) :
      r ∈ rawMarks d N (tone e) := by
    rw [origin_union d hN he]
    exact Set.mem_iUnion.mpr ⟨t,Set.mem_iUnion.mpr ⟨ht,hr⟩⟩
  have hfin (t : ℕ) (ht : t ∈ (S : Set ℕ)) : (startClass d (N/t) t).Finite :=
    (finite_marks d hN).subset fun _ hr => (hs t ht hr).1
  have hsep : (S : Set ℕ).PairwiseDisjoint (fun t => startClass d (N/t) t) := by
    intro i hi j hj hij
    apply Set.disjoint_left.mpr
    rintro r ⟨a,ha,hi'⟩ ⟨b,hb,hj'⟩
    obtain ⟨di,ei⟩ := ht' hi
    obtain ⟨dj,ej⟩ := ht' hj
    have hx := (start_color r hi').symm.trans (start_color r hj')
    rw [ha,hb,ei,ej] at hx
    have hab : N/i = N/j := by rcases he with rfl|rfl <;> omega
    apply hij
    apply Nat.eq_of_mul_eq_mul_left (div_pos' di)
    rw [Nat.div_mul_cancel (Nat.mem_divisors.mp di).1,hab,
      Nat.div_mul_cancel (Nat.mem_divisors.mp dj).1]
  rw [origin_union d hN he,S.finite_toSet.ncard_biUnion hfin hsep,finsum_mem_coe_finset]
  exact sum_congr rfl fun i hi => start_class_count d _ (Nat.pos_of_mem_divisors (ht' hi).1)

#print axioms residual_sum
#print axioms origin_sum
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
