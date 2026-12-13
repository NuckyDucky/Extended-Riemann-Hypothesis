import SignedPrimePairFixedWindow
import CylinderOrderedPaint

/-! Compare field with field, on the identical prime set. In this
degree-24 example the raw character mass has to be doubled first. -/
namespace FieldTarget.PrimePairs
open ArtinPrimitiveRootsConjecture MinimalCompositum PrimeHorn Finset DyadicPrimeWindow
open IntermediateField SuperZetaResearch.Discriminant23SplitMass
open scoped Classical Quaternion
open private discriminant23_not_dvd_discr from Discriminant23CubicRootTrace
noncomputable section

theorem sextic_base_eq : base Sextic = discriminant23QuadraticSubfield := by
  let : Algebra.IsQuadraticExtension ℚ Quadratic := ⟨discriminant23QuadraticSubfield_finrank⟩
  let H := discriminant23QuadraticSubfield.fixingSubgroup
  let D := commutator (Sextic ≃ₐ[ℚ] Sextic)
  have hH : Nat.card H = 3 := by
    change Nat.card discriminant23QuadraticSubfield.fixingSubgroup = 3
    rw [IsGalois.card_fixingSubgroup_eq_finrank discriminant23QuadraticSubfield]
    have h := Module.finrank_mul_finrank ℚ Quadratic Sextic
    rw [discriminant23QuadraticSubfield_finrank,discriminant23_galois_field_finrank] at h
    change 2 * Module.finrank ↥discriminant23QuadraticSubfield Discriminant23GaloisField = 6 at h
    omega
  have hle : D ≤ H := by
    have hker := AlgEquiv.ker_restrictNormalHom (F := ℚ) (K₁ := Sextic) Quadratic
    change (AlgEquiv.restrictNormalHom Quadratic (K₁ := Sextic)).ker =
      discriminant23QuadraticSubfield.val.fieldRange.fixingSubgroup at hker
    rw [fieldRange_val] at hker
    change D ≤ discriminant23QuadraticSubfield.fixingSubgroup
    rw [← hker]
    let : IsAbelianGalois ℚ Quadratic := IsAbelianGalois.of_algHom quadraticEquiv.toAlgHom
    let : IsMulCommutative (Quadratic ≃ₐ[ℚ] Quadratic) :=
      ⟨(inferInstance : IsAbelianGalois ℚ Quadratic).is_comm⟩
    exact Abelianization.commutator_subset_ker (AlgEquiv.restrictNormalHom Quadratic)
  have hD : D ≠ ⊥ := by
    intro h
    let : IsMulCommutative (Sextic ≃ₐ[ℚ] Sextic) := (commutator_eq_bot_iff _).mp h
    exact discriminant23_galois_nonabelian (show IsAbelianGalois ℚ Sextic from { })
  have hcard : Nat.card D = 3 := by
    have hdiv := Subgroup.card_dvd_of_le hle
    rw [hH] at hdiv
    exact ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp hdiv).resolve_left
      (fun h => hD ((Subgroup.eq_bot_iff_card D).mpr h))
  have hrev : H ≤ D := by
    have h := Subgroup.relIndex_mul_card D H
    rw [inf_eq_left.mpr hle,hcard,hH] at h
    exact Subgroup.relIndex_eq_one.mp (by omega : D.relIndex H = 1)
  unfold base
  rw [show commutator (Sextic ≃ₐ[ℚ] Sextic) = discriminant23QuadraticSubfield.fixingSubgroup
    from le_antisymm hle hrev, IsGalois.fixedField_fixingSubgroup]

abbrev sexticWeight := weight (base Sextic) Sextic
abbrev upperWeight := weight CommutatorField Upper

theorem sextic_normalization (P : PlaceChoices) {m p : ℕ} (hm : 46 ≤ m) (hp : p ∈ shell m) :
    sexticWeight p = 2 * signedPrimeCoefficient P p * Real.log p := by
  have h := mem_filter.mp hp
  have hlo : m < 2*p := (mem_filter.mp h.1).2
  have hd := discriminant23_not_dvd_discr h.2 (by omega)
  let : Algebra.IsQuadraticExtension ℚ Quadratic := ⟨discriminant23QuadraticSubfield_finrank⟩
  have he : signedPrimeCoefficient P p * Real.log p = discriminant23PrimeLogWeight p := by
    rw [← sextic_path_weight P p]
    unfold signedPrimeCoefficient decodedPrimeTrace pathLogWeight
    split_ifs <;> simp
  unfold sexticWeight
  have heq := congrArg (fun K : IntermediateField ℚ Sextic => weight ↥K Sextic p) sextic_base_eq
  change weight ↥(base Sextic) Sextic p = weight Quadratic Sextic p at heq
  rw [heq,weight_eq_good Quadratic Sextic ⟨h.2,hd.1,hd.2⟩,
    relativeGoodPrimeScore_eq_twice_classLogWeight,← he]
  ring

theorem local_field_correction (P : PlaceChoices) {m p : ℕ} (hm : 46 ≤ m) (hp : p ∈ shell m) :
    upperWeight p - sexticWeight p =
      if p%12 = 1 then 3*sexticWeight p else -sexticWeight p := by
  unfold upperWeight
  rw [weight_at_minimal P hm hp,restrictedMark,sextic_normalization P hm hp]
  split <;> ring

theorem local_correction_bound (P : PlaceChoices) {m p : ℕ} (hm : 46 ≤ m) (hp : p ∈ shell m) :
    |upperWeight p - sexticWeight p| ≤ 3 * |sexticWeight p| := by
  rw [local_field_correction P hm hp]
  split
  · rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3)]
  · rw [abs_neg]
    linarith [abs_nonneg (sexticWeight p)]

theorem same_window_correction_bound (P : PlaceChoices) {m : ℕ} (hm : 46 ≤ m) :
    |score upperWeight m - score sexticWeight m| ≤ 3 * ∑ p ∈ shell m, |sexticWeight p| := by
  unfold score
  rw [← sum_sub_distrib,mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ hp => local_correction_bound P hm hp)

theorem same_window_signed (P : PlaceChoices) {m : ℕ} (hm : 46 ≤ m) :
    score upperWeight m - score sexticWeight m =
      4 * (∑ p ∈ (shell m).filter (fun p => p%12 = 1), sexticWeight p) - score sexticWeight m := by
  congr 1
  rw [sum_filter,mul_sum]
  refine sum_congr rfl fun p hp => ?_
  have h := local_field_correction P hm hp
  split <;> split at h <;> first | contradiction | linarith

theorem paint71 (b : ℝ) (hb : b ≠ 0) :
    TwistPaint.twist 71 b ≠ 0 ∧ TwistPaint.upperRead (TwistPaint.twist 71 b) = 0 := by
  constructor
  · intro he
    exact hb (congrArg (fun q : ℍ[ℝ] => q.re) he)
  · norm_num [TwistPaint.twist_filter]

theorem nonzero_lifts (x : ℝ) :
    let v : ℍ[ℝ] := ⟨x,0,1,0⟩
    TwistPaint.I ≠ 0 ∧ v ≠ 0 ∧ TwistPaint.upperRead v - TwistPaint.upperRead TwistPaint.I = x := by
  dsimp only
  rw [TwistPaint.read_xyz,TwistPaint.read_xyz]
  refine ⟨fun h => ?_,fun h => ?_,?_⟩
  · have ht := congrArg (fun q : ℍ[ℝ] => q.imI) h
    norm_num [TwistPaint.I] at ht
  · have ht := congrArg (fun q : ℍ[ℝ] => q.imJ) h
    norm_num at ht
  · simp [TwistPaint.I]

end
end FieldTarget.PrimePairs

#print axioms FieldTarget.PrimePairs.sextic_base_eq
#print axioms FieldTarget.PrimePairs.sextic_normalization
#print axioms FieldTarget.PrimePairs.local_field_correction
#print axioms FieldTarget.PrimePairs.local_correction_bound
#print axioms FieldTarget.PrimePairs.same_window_correction_bound
#print axioms FieldTarget.PrimePairs.same_window_signed
#print axioms FieldTarget.PrimePairs.paint71
#print axioms FieldTarget.PrimePairs.nonzero_lifts
