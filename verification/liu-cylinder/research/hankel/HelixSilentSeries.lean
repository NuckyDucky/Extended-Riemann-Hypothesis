import HelixSilent
import HelixSeries

/-! The series for grids whose difference stays zero everywhere.
Only a power of the Riemann zeta function and the shift by 3 remain. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset
open scoped LSeries.notation
variable {N : ℕ}

def quietPart (d N t : ℕ) : Set (Mark (d+1)) := prepend t '' quiet d (N/t)

theorem quiet_partition (d : ℕ) (hN : 0 < N) :
    quiet (d+1) N = ⋃ t ∈ (N.divisors : Set ℕ), quietPart d N t := by
  ext r
  simp only [Set.mem_iUnion,quietPart,Set.mem_image]
  constructor
  · rintro ⟨hr,hz⟩
    rw [partition d hN] at hr
    simp only [Set.mem_iUnion,part,Set.mem_image] at hr
    obtain ⟨t,ht,s,hs,rfl⟩ := hr
    exact ⟨t,ht,s,⟨hs,hz⟩,rfl⟩
  · rintro ⟨t,ht,s,⟨hs,hz⟩,rfl⟩
    exact ⟨(prepend_iff ht s).mpr hs,hz⟩

theorem quiet_step (d : ℕ) (hN : 0 < N) :
    equalCount (d+1) N = ∑ t ∈ N.divisors, equalCount d t := by
  have hsub (t : ℕ) : quietPart d N t ⊆ part d N t := by
    rintro _ ⟨s,hs,rfl⟩
    exact ⟨s,hs.1,rfl⟩
  have hsep : (N.divisors : Set ℕ).PairwiseDisjoint (quietPart d N) := by
    intro i hi j hj h
    exact Disjoint.mono (hsub i) (hsub j) (separate_parts d N hi hj h)
  have hfin (i : ℕ) (h : i ∈ (N.divisors : Set ℕ)) : (quietPart d N i).Finite := by
    have hpos := Nat.pos_of_mem_divisors (show i ∈ N.divisors from h)
    have hle := Nat.le_of_dvd hN (Nat.mem_divisors.mp h).1
    exact ((finite_marks d (Nat.div_pos hle hpos)).image _).subset (hsub i)
  rw [equalCount,quiet_partition d hN,N.divisors.finite_toSet.ncard_biUnion hfin hsep,
    finsum_mem_coe_finset,← Nat.sum_div_divisors N (equalCount d)]
  exact sum_congr rfl fun i _ => Set.ncard_image_of_injective _ (prepend_injective i)

def equalTerms (d n : ℕ) : ℂ := if n = 0 then 0 else (equalCount d n : ℂ)

theorem equal_zero : equalTerms 0 = pulse ⍟ 1 := by
  funext n
  rw [convolution_one]
  by_cases hn : n = 0
  · simp [equalTerms,hn]
  rw [equalTerms,ite_eq_right hn,quiet_start (Nat.pos_of_ne_zero hn)]
  simp [pulse,Nat.mem_divisors,hn]

theorem equal_step (d : ℕ) : equalTerms (d+1) = equalTerms d ⍟ 1 := by
  funext n
  rw [convolution_one]
  by_cases hn : n = 0
  · simp [equalTerms,hn]
  rw [equalTerms,ite_eq_right hn,quiet_step d (Nat.pos_of_ne_zero hn)]
  push_cast
  exact sum_congr rfl fun k hk => (ite_eq_right (Nat.pos_of_mem_divisors hk).ne').symm

def silentFormula (d : ℕ) (s : ℂ) := 1/(3:ℂ)^s * riemannZeta s ^ (d+1)

theorem equal_sum (d : ℕ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (equalTerms d) s (silentFormula d s) := by
  have hz := LSeriesHasSum_one hs
  induction d with
  | zero =>
    rw [equal_zero,silentFormula,pow_one]
    exact (pulse_sum s).convolution hz
  | succ d ih =>
    rw [equal_step,silentFormula,pow_succ,← mul_assoc]
    exact ih.convolution hz

theorem silent_series {ps : List ℕ} (hi : independent ps) {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (fun n => ((silent ps n).ncard : ℂ)) s (silentFormula ps.length s) := by
  refine (LSeriesHasSum_congr _ _ ?_).mpr (equal_sum ps.length hs)
  intro n hn
  rw [equalTerms,ite_eq_right hn,silent_count hi (Nat.pos_of_ne_zero hn)]

#print axioms quiet_step
#print axioms equal_sum
#print axioms silent_series
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
