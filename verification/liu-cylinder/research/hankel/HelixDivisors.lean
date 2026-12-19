import HelixCensus
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.NumberTheory.Divisors

/-! Removing one direction amounts to a divisor sum. This formula holds at
every positive even height, including those with hidden signs. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset
variable {d N : ℕ}

def prepend (t : ℕ) (r : Mark d) : Mark (d+1) := (Fin.cons t r.1,r.2)
def rest (r : Mark (d+1)) : Mark d := (Fin.tail r.1,r.2)

theorem prepend_injective (t : ℕ) : Function.Injective (prepend (d:=d) t) := by
  apply Function.LeftInverse.injective (g:=rest)
  intro r
  simp [rest,prepend]

theorem rejoin (r : Mark (d+1)) : prepend (r.1 0) (rest r) = r := by
  simp [prepend,rest,Fin.cons_self_tail]

theorem prepend_iff {t : ℕ} (ht : t ∈ N.divisors) (r : Mark d) :
    prepend t r ∈ marks (d+1) N ↔ r ∈ marks d (N/t) := by
  have hpos := Nat.pos_of_mem_divisors ht
  have he (a : ℕ) : t*a = N ↔ a = N/t := by
    constructor
    · intro h
      rw [← h, Nat.mul_div_cancel_left _ hpos]
    · rintro rfl
      exact Nat.mul_div_cancel' (Nat.mem_divisors.mp ht).1
  have hh : weight (prepend t r).1 = t * weight r.1 := by
    simp [weight,prepend,Fin.prod_univ_succ]
  simp only [marks,Set.mem_ofPred_eq,hh,mul_assoc,he]
  rfl

def part (d N t : ℕ) : Set (Mark (d+1)) := prepend t '' marks d (N/t)

theorem partition (d : ℕ) (hN : 0 < N) :
    marks (d+1) N = ⋃ t ∈ (N.divisors : Set ℕ), part d N t := by
  ext r
  simp only [Set.mem_iUnion,mem_coe,part,Set.mem_image]
  constructor
  · intro hr
    have ht : r.1 0 ∈ N.divisors := by
      obtain ⟨b,c,h,_⟩ := hr
      apply Nat.mem_divisors.mpr
      refine ⟨?_,hN.ne'⟩
      rw [← h]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_prod_of_mem _ (mem_univ 0)) _) _
    refine ⟨r.1 0,ht,rest r,(prepend_iff ht _).mp ?_,rejoin r⟩
    rwa [rejoin]
  · rintro ⟨t,ht,s,hs,rfl⟩
    exact (prepend_iff ht s).mpr hs

theorem separate_parts (d N : ℕ) : (N.divisors : Set ℕ).PairwiseDisjoint (part d N) := by
  intro i _ j _ h
  change Disjoint (part d N i) (part d N j)
  rw [Set.disjoint_left]
  rintro _ ⟨s,_,rfl⟩ ⟨t,_,he⟩
  apply h
  simpa [prepend] using (congrArg (fun r : Mark (d+1) => r.1 0) he.symm)

theorem divisor_step (d : ℕ) (hN : 0 < N) :
    total (d+1) N = ∑ t ∈ N.divisors, total d t := by
  have hfin (i : ℕ) (h : i ∈ (N.divisors : Set ℕ)) : (part d N i).Finite := by
    have hpos := Nat.pos_of_mem_divisors (show i ∈ N.divisors from h)
    have hle := Nat.le_of_dvd hN (Nat.mem_divisors.mp h).1
    exact (finite_marks d (Nat.div_pos hle hpos)).image _
  rw [total,partition d hN,N.divisors.finite_toSet.ncard_biUnion hfin (separate_parts d N),
    finsum_mem_coe_finset,← Nat.sum_div_divisors N (total d)]
  exact sum_congr rfl fun i _ => Set.ncard_image_of_injective _ (prepend_injective i)

#print axioms divisor_step
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
