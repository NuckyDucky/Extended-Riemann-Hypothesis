import HelixShade
import HelixBase

/-! Choosing any class of residuals commutes with removing an axis.
An arbitrary sign test at the base only needs one copy of the zero class. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset
variable {N : ℕ}

def tintedPart (d N t : ℕ) (P : ℤ → Prop) : Set (Mark (d+1)) :=
  prepend t '' subsetMarks d (N/t) P

theorem tinted_partition (d : ℕ) (hN : 0 < N) (P : ℤ → Prop) :
    subsetMarks (d+1) N P = ⋃ t ∈ (N.divisors : Set ℕ), tintedPart d N t P := by
  ext r
  simp only [Set.mem_iUnion,tintedPart,Set.mem_image]
  constructor
  · rintro ⟨hr,hz⟩
    rw [partition d hN] at hr
    simp only [Set.mem_iUnion,part,Set.mem_image] at hr
    obtain ⟨t,ht,s,hs,rfl⟩ := hr
    exact ⟨t,ht,s,⟨hs,hz⟩,rfl⟩
  · rintro ⟨t,ht,s,⟨hs,hz⟩,rfl⟩
    exact ⟨(prepend_iff ht s).mpr hs,hz⟩

theorem tint_step (d : ℕ) (hN : 0 < N) (P : ℤ → Prop) :
    (subsetMarks (d+1) N P).ncard = ∑ t ∈ N.divisors, (subsetMarks d t P).ncard := by
  have hsub (t : ℕ) : tintedPart d N t P ⊆ part d N t := by
    rintro _ ⟨s,hs,rfl⟩
    exact ⟨s,hs.1,rfl⟩
  have hsep : (N.divisors : Set ℕ).PairwiseDisjoint (fun t => tintedPart d N t P) := by
    intro i hi j hj h
    exact Disjoint.mono (hsub i) (hsub j) (separate_parts d N hi hj h)
  have hfin (i : ℕ) (h : i ∈ (N.divisors : Set ℕ)) : (tintedPart d N i P).Finite := by
    have hpos := Nat.pos_of_mem_divisors (show i ∈ N.divisors from h)
    have hle := Nat.le_of_dvd hN (Nat.mem_divisors.mp h).1
    exact ((finite_marks d (Nat.div_pos hle hpos)).image _).subset (hsub i)
  rw [tinted_partition d hN P,N.divisors.finite_toSet.ncard_biUnion hfin hsep,
    finsum_mem_coe_finset,← Nat.sum_div_divisors N (fun t => (subsetMarks d t P).ncard)]
  exact sum_congr rfl fun i _ => Set.ncard_image_of_injective _ (prepend_injective i)

/-- A test for a nonzero sign can use all divisors, since they never collide. -/
theorem tint_base (hN : 0 < N) (P : ℤ → Prop) [DecidablePred P] (hz : ¬P 0)
    (hm : ∀ a z : ℤ, 0 < a → (P (a*z) ↔ P z)) :
    (subsetMarks 0 N P).ncard = (N.divisors.filter (fun c => P (chi c))).card := by
  let S := N.divisors.filter (fun c => P (chi c))
  have hsub : (S : Set ℕ) ⊆ (representatives N : Set ℕ) := by
    intro c hc
    obtain ⟨hd,hp⟩ := mem_filter.mp hc
    exact mem_filter.mpr ⟨hd,Or.inl fun h => hz ((chi_zero c).mpr h ▸ hp)⟩
  have he (c : ℕ) (hc : c ∈ N.divisors) : P (bare N c).2 ↔ P (chi c) := by
    have ht := Nat.div_pos (Nat.le_of_dvd hN (Nat.mem_divisors.mp hc).1)
      (Nat.pos_of_mem_divisors hc)
    exact hm (2*((N/c:ℕ):ℤ)) (chi c) (by positivity)
  have hset : subsetMarks 0 N P = bare N '' (S : Set ℕ) := by
    rw [subsetMarks,bare_image hN]
    ext r
    constructor
    · rintro ⟨⟨c,hc,rfl⟩,hp⟩
      have hd := (mem_filter.mp hc).1
      exact ⟨c,mem_filter.mpr ⟨hd,(he c hd).mp hp⟩,rfl⟩
    · rintro ⟨c,hc,rfl⟩
      exact ⟨⟨c,hsub hc,rfl⟩,(he c (mem_filter.mp hc).1).mpr (mem_filter.mp hc).2⟩
  rw [hset,((bare_injective hN).mono hsub).ncard_image,Set.ncard_coe_finset]

#print axioms tint_step
#print axioms tint_base
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
