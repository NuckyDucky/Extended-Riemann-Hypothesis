import HelixOrigin

/-! The excess at the first reading acquires a three-phase weight each
time an axis is added. Its zero-axis value equals the residual excess. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset
variable {N : ℕ}

def startPart (d N t : ℕ) (P : ℤ → Prop) : Set (Mark (d+1)) :=
  prepend t '' rawMarks d (N/t) (fun z => P (chi t*z))

theorem start_partition (d : ℕ) (hN : 0 < N) (P : ℤ → Prop) :
    rawMarks (d+1) N P = ⋃ t ∈ (N.divisors : Set ℕ), startPart d N t P := by
  ext r
  simp only [Set.mem_iUnion,startPart,Set.mem_image]
  constructor
  · rintro ⟨hr,hz⟩
    rw [partition d hN] at hr
    simp only [Set.mem_iUnion,part,Set.mem_image] at hr
    obtain ⟨t,ht,s,hs,rfl⟩ := hr
    rw [first_prepend] at hz
    exact ⟨t,ht,s,⟨hs,hz⟩,rfl⟩
  · rintro ⟨t,ht,s,⟨hs,hz⟩,rfl⟩
    exact ⟨(prepend_iff ht s).mpr hs,by rwa [first_prepend]⟩

theorem raw_step (d : ℕ) (hN : 0 < N) (P : ℤ → Prop) :
    (rawMarks (d+1) N P).ncard = ∑ t ∈ N.divisors, (rawMarks d (N/t) (fun z => P (chi t*z))).ncard := by
  have hsub (t : ℕ) : startPart d N t P ⊆ part d N t := by
    rintro _ ⟨s,hs,rfl⟩
    exact ⟨s,hs.1,rfl⟩
  have hsep : (N.divisors : Set ℕ).PairwiseDisjoint (fun t => startPart d N t P) := by
    intro i hi j hj h
    exact Disjoint.mono (hsub i) (hsub j) (separate_parts d N hi hj h)
  have hfin (i : ℕ) (h : i ∈ (N.divisors : Set ℕ)) : (startPart d N i P).Finite := by
    have hpos := Nat.pos_of_mem_divisors (show i ∈ N.divisors from h)
    have hle := Nat.le_of_dvd hN (Nat.mem_divisors.mp h).1
    exact ((finite_marks d (Nat.div_pos hle hpos)).image _).subset (hsub i)
  rw [start_partition d hN P,N.divisors.finite_toSet.ncard_biUnion hfin hsep,
    finsum_mem_coe_finset]
  exact sum_congr rfl fun i _ => Set.ncard_image_of_injective _ (prepend_injective i)

def rawExcess (d N : ℕ) : ℤ :=
  ((rawMarks d N (0 < ·)).ncard : ℤ) - (rawMarks d N (· < 0)).ncard

theorem raw_read {ps : List ℕ} (hi : independent ps) (hN : 0 < N) :
    ((firstSet ps N (0 < ·)).ncard : ℤ) - (firstSet ps N (· < 0)).ncard =
    rawExcess ps.length N := by
  rw [first_count hi hN,first_count hi hN,rawExcess]

theorem raw_zero (N : ℕ) : rawExcess 0 N = excess 0 N := by
  have h (P : ℤ → Prop) : rawMarks 0 N P = subsetMarks 0 N P := by
    ext r
    simp [rawMarks,subsetMarks,atStart,weight,chi]
  rw [rawExcess,h,h,excess]

theorem raw_successor (d : ℕ) (hN : 0 < N) :
    rawExcess (d+1) N = ∑ t ∈ N.divisors, chi t * rawExcess d (N/t) := by
  rw [rawExcess,raw_step d hN,raw_step d hN,Nat.cast_sum,Nat.cast_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro t _
  have opts : chi t = 0 ∨ chi t = 1 ∨ chi t = -1 := by unfold chi;split_ifs <;> simp
  rcases opts with h|h|h
  · simp [h]
  · simp [h,rawExcess]
  · simp [h,rawExcess]

#print axioms raw_read
#print axioms raw_zero
#print axioms raw_successor
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
