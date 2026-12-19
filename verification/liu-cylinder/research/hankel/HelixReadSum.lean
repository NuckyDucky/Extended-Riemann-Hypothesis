import HelixShade
import HelixBase

/-! Integrate any function of the recovered residual over a finite grid
population. A test that vanishes at zero may use every divisor. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset
variable {N : ℕ}

def readSum (F : ℤ → ℤ) (ps : List ℕ) (N : ℕ) : ℤ :=
  ∑ᶠ g ∈ grids ps N, F (color g)

def markSum (F : ℤ → ℤ) (d N : ℕ) : ℤ :=
  ∑ᶠ r ∈ marks d N, F r.2

theorem read_mark (F : ℤ → ℤ) {ps : List ℕ} (hi : independent ps) (hN : 0 < N) :
    readSum F ps N = markSum F ps.length N := by
  rw [readSum,grids_image hi hN,finsum_mem_image (marks_injective hi hN),markSum]
  exact finsum_mem_congr rfl fun r hr => congrArg F (color_draw hi hN hr)

theorem mark_rec (F : ℤ → ℤ) (d : ℕ) (hN : 0 < N) :
    markSum F (d+1) N = ∑ t ∈ N.divisors, markSum F d t := by
  have hfin (i : ℕ) (h : i ∈ (N.divisors : Set ℕ)) : (part d N i).Finite := by
    have hpos := Nat.pos_of_mem_divisors (show i ∈ N.divisors from h)
    have hle := Nat.le_of_dvd hN (Nat.mem_divisors.mp h).1
    exact (finite_marks d (Nat.div_pos hle hpos)).image _
  rw [markSum,partition d hN,finsum_mem_biUnion (separate_parts d N)
    N.divisors.finite_toSet hfin,finsum_mem_coe_finset,← Nat.sum_div_divisors N (markSum F d)]
  apply sum_congr rfl
  intro i _
  rw [part,finsum_mem_image (prepend_injective i).injOn]
  rfl

theorem mark_base (F : ℤ → ℤ) (hf : F 0 = 0) (hN : 0 < N) :
    markSum F 0 N = ∑ c ∈ N.divisors, F (2*((N/c : ℕ):ℤ)*chi c) := by
  rw [markSum,bare_image hN,finsum_mem_image (bare_injective hN),finsum_mem_coe_finset]
  change (∑ c ∈ representatives N, F (2*((N/c : ℕ):ℤ)*chi c)) = _
  refine sum_subset (filter_subset keep N.divisors) ?_
  intro c hc h
  have hd : 3 ∣ c := by
    by_contra h3
    exact h (mem_filter.mpr ⟨hc,Or.inl h3⟩)
  rw [(chi_zero _).mpr hd,mul_zero,hf]

#print axioms read_mark
#print axioms mark_rec
#print axioms mark_base
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
