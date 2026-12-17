import LiuPrime

/-! The finite part of the original field cylinder on the 4.37 import path.
The definitions are extracted verbatim from validation/dottie-score/
dedekind-mixed-theta/{DyadicCellArea,DedekindGaloisSplitCells,
DedekindCenteredPrimeArea}.lean and validation/prime-cylinder/
AllFieldGreenRanks.lean. Keep the original cell endpoints and weights.
The historical all-field descent is separate. -/

namespace DyadicPrimeWindow
open Finset
noncomputable section

/-- The integer indices in the dyadic shell throughout a cutoff cell. -/
def cellIndices (m : ℕ) : Finset ℕ :=
  (range (m + 1)).filter (fun n ↦ m < 2 * n)

private def clippedLogEndpoint (U V : ℝ) (m : ℕ) : ℝ :=
  max U (min V (Real.log (m : ℝ)))

/-- Integrate the positive part of each cell score against the exponential
weight, clipping both ends to the requested log interval. -/
def positiveAreaCellSum (score : ℕ → ℝ) (a U V : ℝ) : ℝ :=
  ∑ m ∈ Finset.Ico ⌊Real.exp U⌋₊ ⌈Real.exp V⌉₊,
    max (score m) 0 / a *
      (Real.exp (-a * clippedLogEndpoint U V m) -
        Real.exp (-a * clippedLogEndpoint U V (m + 1)))

def cellWidth (U V : ℝ) (m : ℕ) :=
  (Real.exp (-(1/2 : ℝ) * clippedLogEndpoint U V m) -
   Real.exp (-(1/2 : ℝ) * clippedLogEndpoint U V (m+1))) / (1/2 : ℝ)

theorem cellWidth_nonneg (U V : ℝ) (m : ℕ) : 0 ≤ cellWidth U V m := by
  have hl : Real.log (m:ℝ) ≤ Real.log ((m+1:ℕ):ℝ) := by
    by_cases hm : m = 0
    · simp [hm]
    exact Real.log_le_log (by positivity) (by push_cast; linarith)
  have he : clippedLogEndpoint U V m ≤ clippedLogEndpoint U V (m+1) :=
    max_le_max_left _ (min_le_min_left _ hl)
  exact div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))) (by norm_num)

theorem area_weighted (score : ℕ → ℝ) (U V : ℝ) :
    positiveAreaCellSum score (1/2) U V =
      ∑ m ∈ Finset.Ico ⌊Real.exp U⌋₊ ⌈Real.exp V⌉₊, cellWidth U V m * max (score m) 0 := by
  unfold positiveAreaCellSum cellWidth
  refine Finset.sum_congr rfl fun m _ => ?_
  ring

end
end DyadicPrimeWindow

namespace FieldTarget
open NumberField DyadicPrimeWindow Finset
open scoped Classical NumberField
noncomputable section

local notation "ratSpan" => fun (p : ℕ) ↦ Ideal.span ({(p : ℤ)} : Set ℤ)

variable (K : Type*) [Field K] [NumberField K]

/-- Complete splitting of a rational prime, expressed as the number of
prime ideals above it. -/
def rationalPrimeSplitsCompletely (p : ℕ) : Prop :=
  ((ratSpan p).primesOver (𝓞 K)).ncard = Module.finrank ℚ K

/-- Count the integers in the cell and subtract the field's log mass
on completely split rational primes. -/
def centeredSplitPrimeCellScore (m : ℕ) : ℝ :=
  ((m - m / 2 : ℕ) : ℝ) - (Module.finrank ℚ K : ℝ) *
    ∑ p ∈ ((cellIndices m).filter Nat.Prime).filter (rationalPrimeSplitsCompletely K), Real.log p

/-- Number of rational primes up to and including `m` which split completely in `L`. -/
def fieldGreenRank (L : Type*) [Field L] [NumberField L] (m : ℕ) : ℕ :=
  ((range (m + 1)).filter fun p ↦ p.Prime ∧ rationalPrimeSplitsCompletely L p).card

theorem fieldGreenRank_succ (L : Type*) [Field L] [NumberField L] (m : ℕ) :
    fieldGreenRank L (m+1) = fieldGreenRank L m +
      if (m+1).Prime ∧ rationalPrimeSplitsCompletely L (m+1) then 1 else 0 := by
  classical
  unfold fieldGreenRank
  rw [range_add_one (n := m+1), filter_insert]
  split_ifs <;> simp

/-- Group the original clipped cell contributions by the field's own green rank. -/
def fieldGreenRankArea (L : Type*) [Field L] [NumberField L] (U V : ℝ) : ℝ :=
  let cells := Finset.Ico ⌊Real.exp U⌋₊ ⌈Real.exp V⌉₊
  ∑ j ∈ cells.image (fieldGreenRank L),
    ∑ m ∈ cells.filter (fun m ↦ fieldGreenRank L m = j),
      max (centeredSplitPrimeCellScore L m) 0 / (1/2 : ℝ) *
        (Real.exp (-(1/2 : ℝ) * clippedLogEndpoint U V m) -
         Real.exp (-(1/2 : ℝ) * clippedLogEndpoint U V (m+1)))

theorem fieldGreenRankArea_eq (L : Type*) [Field L] [NumberField L] (U V : ℝ) :
    fieldGreenRankArea L U V = positiveAreaCellSum (centeredSplitPrimeCellScore L) (1/2) U V := by
  classical
  unfold fieldGreenRankArea positiveAreaCellSum
  exact sum_fiberwise_of_maps_to (fun m hm ↦ mem_image_of_mem _ hm) _

end
end FieldTarget

#print axioms FieldTarget.fieldGreenRankArea_eq
#print axioms DyadicPrimeWindow.area_weighted
