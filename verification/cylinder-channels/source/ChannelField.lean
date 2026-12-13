import ChannelDyadic
import SignedPrimePairTower
import ClassReadout

namespace FieldTarget.PrimePairs.ChannelField

open ArtinPrimitiveRootsConjecture DyadicPrimeWindow MinimalCompositum PrimeHorn
open ChannelDyadic
open scoped Classical
noncomputable section

theorem field_of_area (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    (h : CofinalPositiveCellArea (score (weight (base L) L))) : DedekindZetaRH L := by
  by_contra hn
  exact (persistent_block_excess_iff (base L) L).mp (bad_field_persistent_blocks L hn) h

theorem field_of_variance (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    (h : VarBudget (weight (base L) L)) : DedekindZetaRH L :=
  field_of_area L (area_of_variance _ h)

theorem restricted_score (P : PlaceChoices) {m : ℕ} (hm : 46 ≤ m) :
    score (restrictedMark P) m = score (weight CommutatorField Upper) m := by
  unfold score
  exact Finset.sum_congr rfl fun _ hp => (weight_at_minimal P hm hp).symm

theorem restricted_area (P : PlaceChoices) {U V : ℝ} (hu : Real.log 46 ≤ U) :
    positiveAreaCellSum (score (restrictedMark P)) (1/2) U V =
      positiveAreaCellSum (score (weight CommutatorField Upper)) (1/2) U V := by
  have hfloor : 46 ≤ ⌊Real.exp U⌋₊ := Nat.le_floor (by
    have h := (Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 46)).mp hu
    exact_mod_cast h)
  unfold positiveAreaCellSum
  exact Finset.sum_congr rfl fun m hm => by
    rw [restricted_score P (hfloor.trans (Finset.mem_Ico.mp hm).1)]

theorem tower_of_restricted_variance (P : PlaceChoices) (h : VarBudget (restrictedMark P)) :
    DedekindZetaRH Upper ∧ DedekindZetaRH Discriminant23GaloisField := by
  have ha : CofinalPositiveCellArea (score (weight CommutatorField Upper)) :=
    (cofinalPositiveCellArea_congr (fun _ hm => restricted_score P hm)).mp
      (area_of_variance _ h)
  have hr : DedekindZetaRH Upper := field_of_area Upper ha
  let e : Sextic →ₐ[ℚ] Upper := sexticInUpper.val.comp
    (sexticEquiv.trans sexticInUpperEquiv.symm).toAlgHom
  exact ⟨hr, dedekindZetaRH_of_galois_embedding Sextic Upper e hr⟩

theorem restrictedMark_bound (P : PlaceChoices) {p : ℕ} (hp : p.Prime) :
    |restrictedMark P p| ≤ 16 * Real.log p := by
  have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
  unfold restrictedMark
  split
  · rw [abs_mul, abs_of_nonneg hlog, abs_mul]
    rcases ClassReadout.possible P p with h | h | h <;> norm_num [h] <;> linarith only [hlog]
  · simpa only [abs_zero] using mul_nonneg (by norm_num : (0:ℝ) ≤ 16) hlog

theorem weight_bound (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    {p : ℕ} (hp : p.Prime) : |weight K L p| ≤ degreeSum K L * Real.log p := by
  have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
  rw [weight, abs_mul, abs_of_nonneg hlog]
  exact mul_le_mul_of_nonneg_right (mark_bound K L p) hlog

end
end FieldTarget.PrimePairs.ChannelField

#print axioms FieldTarget.PrimePairs.ChannelField.field_of_area
#print axioms FieldTarget.PrimePairs.ChannelField.field_of_variance
#print axioms FieldTarget.PrimePairs.ChannelField.restricted_score
#print axioms FieldTarget.PrimePairs.ChannelField.restricted_area
#print axioms FieldTarget.PrimePairs.ChannelField.tower_of_restricted_variance
#print axioms FieldTarget.PrimePairs.ChannelField.restrictedMark_bound
#print axioms FieldTarget.PrimePairs.ChannelField.weight_bound
