import HelixSwitch

/-! Adding a prime coordinate turns agreement into a divisor sum
weighted by the same character as the initial difference. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset ArithmeticFunction
variable {N d m t : ℕ}

def pairedPart (d N t : ℕ) (P : ℤ → Prop) : Set (Mark (d+1)) :=
  prepend t '' pairedMarks d (N/t) (fun z => P (chi t*z))

theorem paired_partition (d : ℕ) (hN : 0 < N) (P : ℤ → Prop) :
    pairedMarks (d+1) N P = ⋃ t ∈ (N.divisors : Set ℕ), pairedPart d N t P := by
  ext r
  simp only [Set.mem_iUnion,pairedPart,Set.mem_image]
  constructor
  · rintro ⟨hr,hz⟩
    rw [partition d hN] at hr
    simp only [Set.mem_iUnion,part,Set.mem_image] at hr
    obtain ⟨t,ht,s,hs,rfl⟩ := hr
    rw [paired_prepend] at hz
    exact ⟨t,ht,s,⟨hs,hz⟩,rfl⟩
  · rintro ⟨t,ht,s,⟨hs,hz⟩,rfl⟩
    exact ⟨(prepend_iff ht s).mpr hs,by rwa [paired_prepend]⟩

theorem paired_step (d : ℕ) (hN : 0 < N) (P : ℤ → Prop) :
    (pairedMarks (d+1) N P).ncard = ∑ t ∈ N.divisors, (pairedMarks d (N/t) (fun z => P (chi t*z))).ncard := by
  have hsub (t : ℕ) : pairedPart d N t P ⊆ part d N t := by
    rintro _ ⟨s,hs,rfl⟩
    exact ⟨s,hs.1,rfl⟩
  have hsep : (N.divisors : Set ℕ).PairwiseDisjoint (fun t => pairedPart d N t P) := by
    intro i hi j hj h
    exact Disjoint.mono (hsub i) (hsub j) (separate_parts d N hi hj h)
  have hfin (i : ℕ) (h : i ∈ (N.divisors : Set ℕ)) : (pairedPart d N i P).Finite := by
    have hpos := Nat.pos_of_mem_divisors (show i ∈ N.divisors from h)
    have hle := Nat.le_of_dvd hN (Nat.mem_divisors.mp h).1
    exact ((finite_marks d (Nat.div_pos hle hpos)).image _).subset (hsub i)
  rw [paired_partition d hN P,N.divisors.finite_toSet.ncard_biUnion hfin hsep,
    finsum_mem_coe_finset]
  exact sum_congr rfl fun i _ => Set.ncard_image_of_injective _ (prepend_injective i)


theorem agreement_step (d : ℕ) (hN : 0 < N) :
    agreement (d+1) N = ∑ t ∈ N.divisors, chi t * agreement d (N/t) := by
  rw [agreement,paired_step d hN,paired_step d hN,Nat.cast_sum,Nat.cast_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro t _
  have opts : chi t = 0 ∨ chi t = 1 ∨ chi t = -1 := by unfold chi;split_ifs <;> simp
  rcases opts with h|h|h
  · simp [h]
  · simp [h,agreement]
  · simp [h,agreement]


#print axioms paired_step
#print axioms agreement_step
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
