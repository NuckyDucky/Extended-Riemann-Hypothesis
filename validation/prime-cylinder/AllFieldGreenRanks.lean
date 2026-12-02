import NonCMFieldDescent

namespace FieldTarget

open ArtinPrimitiveRootsConjecture DyadicPrimeWindow Finset
open scoped Classical

noncomputable section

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

open private clippedLogEndpoint from DyadicCellArea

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

theorem allRH_of_twelfth_root_sextic_overfield_green_rank_area
    (area : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      (∃ ζ : L, IsPrimitiveRoot ζ 12) → (Discriminant23GaloisField →ₐ[ℚ] L) →
      ∀ κ : ℝ, 0 < κ → κ < 1/2 → ∃ δ > 0, ∀ U₀ : ℝ, ∃ U ≥ U₀, 0 ≤ U ∧
        fieldGreenRankArea L U ((1+δ)*U) ≤ Real.exp (κ*U))
    (K : Type*) [Field K] [NumberField K] : DedekindZetaRH K := by
  apply allRH_of_twelfth_root_sextic_overfield_area _ K
  intro L _ _ _ root inc
  simpa only [CofinalPositiveCellArea, fieldGreenRankArea_eq] using area L root inc

#print axioms fieldGreenRank_succ
#print axioms fieldGreenRankArea_eq
#print axioms allRH_of_twelfth_root_sextic_overfield_green_rank_area

end
end FieldTarget
