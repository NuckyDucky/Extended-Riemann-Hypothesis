import DedekindRelativeGaloisArea

/-! A relative split-prime window is a one-sided excess of nonsplit primes
among those that split in the lower field. This is the sign needed for a
divisibility-versus-size upper bound on that class of primes. -/

namespace FieldTarget

open ArtinPrimitiveRootsConjecture DyadicPrimeWindow Finset
open scoped Classical
open private commutator_fixedField_isAbelian from DedekindSolvableQuotient

noncomputable section

variable (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L]

private def completelySplitPrimesInCell (F : Type*) [Field F] [NumberField F] (m : ℕ) : Finset ℕ :=
  ((cellIndices m).filter Nat.Prime).filter (rationalPrimeSplitsCompletely F)

/-- The log mass of primes that split completely in `K` and fail to
split completely in `L`. -/
def relativeNonsplitPrimeCellMass (m : ℕ) : ℝ :=
  ∑ p ∈ (completelySplitPrimesInCell K m).filter (fun p ↦ ¬ rationalPrimeSplitsCompletely L p),
    Real.log p

/-- Center the relative nonsplit mass on the lower field's actual
split-prime mass, using the ratio of the field degrees. -/
def relativeNonsplitPrimeCellScore (m : ℕ) : ℝ :=
  (Module.finrank ℚ L : ℝ) * relativeNonsplitPrimeCellMass K L m -
    ((Module.finrank ℚ L : ℝ) - (Module.finrank ℚ K : ℝ)) *
      ∑ p ∈ completelySplitPrimesInCell K m, Real.log p

private theorem prime_not_dvd_discr_of_late_cell (F : Type*) [Field F] [NumberField F]
    {m p : ℕ} (hm : 2 * (NumberField.discr F).natAbs ≤ m) (hp : p ∈ cellIndices m) :
    ¬ (p : ℤ) ∣ NumberField.discr F := by
  have hpLo : m < 2 * p := (Finset.mem_filter.mp hp).2
  have hpLarge : (NumberField.discr F).natAbs < p := by omega
  intro hd
  have hNat : p ∣ (NumberField.discr F).natAbs := by
    simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hd
  have hpos : 0 < (NumberField.discr F).natAbs := Int.natAbs_pos.mpr (NumberField.discr_ne_zero F)
  exact hpLarge.not_ge (Nat.le_of_dvd hpos hNat)

theorem relativeNonsplitPrimeCellScore_eq_splitDifference
    [Algebra K L] [IsGalois ℚ K] [IsGalois ℚ L] {m : ℕ}
    (hK : 2 * (NumberField.discr K).natAbs ≤ m) (hL : 2 * (NumberField.discr L).natAbs ≤ m) :
    relativeNonsplitPrimeCellScore K L m =
      centeredSplitPrimeCellScore L m - centeredSplitPrimeCellScore K m := by
  let sK := completelySplitPrimesInCell K m
  let sL := completelySplitPrimesInCell L m
  have hFilter : sK.filter (rationalPrimeSplitsCompletely L) = sL := by
    ext p
    simp only [sK, sL, completelySplitPrimesInCell, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hp, _⟩, hSplit⟩
      exact ⟨hp, hSplit⟩
    · rintro ⟨⟨hCell, hp⟩, hSplit⟩
      exact ⟨⟨⟨hCell, hp⟩, rationalPrimeSplitsCompletely_of_tower K L hp
        (prime_not_dvd_discr_of_late_cell K hK hCell) (prime_not_dvd_discr_of_late_cell L hL hCell)
        hSplit⟩, hSplit⟩
  have hPart := Finset.sum_filter_add_sum_filter_not sK (rationalPrimeSplitsCompletely L)
    (fun p ↦ Real.log p)
  rw [hFilter] at hPart
  have hMass : relativeNonsplitPrimeCellMass K L m = (∑ p ∈ sK, Real.log p) - ∑ p ∈ sL, Real.log p := by
    change (∑ p ∈ sK.filter (fun p ↦ ¬ rationalPrimeSplitsCompletely L p), Real.log p) = _
    linarith only [hPart]
  change (Module.finrank ℚ L : ℝ) * relativeNonsplitPrimeCellMass K L m -
      ((Module.finrank ℚ L : ℝ) - (Module.finrank ℚ K : ℝ)) * (∑ p ∈ sK, Real.log p) =
    (((m - m / 2 : ℕ) : ℝ) - (Module.finrank ℚ L : ℝ) * (∑ p ∈ sL, Real.log p)) -
      (((m - m / 2 : ℕ) : ℝ) - (Module.finrank ℚ K : ℝ) * (∑ p ∈ sK, Real.log p))
  rw [hMass]
  ring

theorem cofinalRelativeNonsplitArea_iff_splitDifference [Algebra K L] [IsGalois ℚ K] [IsGalois ℚ L] :
    CofinalPositiveCellArea (relativeNonsplitPrimeCellScore K L) ↔
      CofinalPositiveCellArea (fun m ↦ centeredSplitPrimeCellScore L m - centeredSplitPrimeCellScore K m) := by
  apply cofinalPositiveCellArea_congr
    (M := max (2 * (NumberField.discr K).natAbs) (2 * (NumberField.discr L).natAbs))
  intro m hm
  exact relativeNonsplitPrimeCellScore_eq_splitDifference K L
    ((le_max_left _ _).trans hm) ((le_max_right _ _).trans hm)

/-- The all-field implication in terms of cofinal upper bounds for the
relative nonsplit excess. The commutator-fixed field supplies the base. -/
theorem dedekindZetaRH_of_dirichlet_and_relative_nonsplit_areas
    (hD : ∀ (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m), StripZerosOnLine χ.LFunction)
    (hArea : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      ¬ IsAbelianGalois ℚ L →
        CofinalPositiveCellArea (relativeNonsplitPrimeCellScore
          (IntermediateField.fixedField (commutator (L ≃ₐ[ℚ] L))) L)) : DedekindZetaRH K := by
  apply dedekindZetaRH_of_dirichlet_and_nonabelian_relative_split_areas hD _ K
  intro E _ _ _ hNonabelian
  let F := IntermediateField.fixedField (commutator (E ≃ₐ[ℚ] E))
  let : IsAbelianGalois ℚ F := commutator_fixedField_isAbelian ℚ E
  exact (cofinalRelativeNonsplitArea_iff_splitDifference F E).mp (hArea E hNonabelian)

#print axioms relativeNonsplitPrimeCellScore_eq_splitDifference
#print axioms cofinalRelativeNonsplitArea_iff_splitDifference
#print axioms dedekindZetaRH_of_dirichlet_and_relative_nonsplit_areas

end
end FieldTarget
