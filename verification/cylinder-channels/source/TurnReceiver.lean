import TurnBalance
import CellResidual
import ChannelField

namespace CylinderBand.Twelve

open ArtinPrimitiveRootsConjecture FieldTarget FieldTarget.PrimePairs
open FieldTarget.MinimalCompositum PrimeHorn DyadicPrimeWindow Real
open FieldTarget.PrimePairs.CellResidual

noncomputable section

def turnExcess (P : PlaceChoices) (m : ℕ) : ℝ := turnMass P m - shellWidth m

def identityDeficit (P : PlaceChoices) (m : ℕ) : ℝ := shellWidth m - identityMass P m

theorem cofinal_iff_turnExcess (P : PlaceChoices) :
    CofinalPositiveCellArea (score (restrictedMark P)) ↔ CofinalPositiveCellArea (turnExcess P) := by
  apply cofinal_iff_of_residual _ _ (d := 2) (by norm_num)
  intro ε hε hε'
  obtain ⟨C,hC,M,hM⟩ := abelianSplit_shell_bound P hε hε'
  refine ⟨2*C, by positivity, M, fun m hm => ?_⟩
  rw [(restrictedScore_turn_identity P m).1, turnExcess,
    show 2*(turnMass P m - abelianSplit P m) - 2*(turnMass P m - shellWidth m) =
      -(2*(abelianSplit P m - shellWidth m)) by ring,
    abs_neg, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2), mul_assoc]
  exact mul_le_mul_of_nonneg_left (hM m hm) (by norm_num)

theorem cofinal_iff_identityDeficit (P : PlaceChoices) :
    CofinalPositiveCellArea (score (restrictedMark P)) ↔ CofinalPositiveCellArea (identityDeficit P) := by
  apply cofinal_iff_of_residual _ _ (d := 1) (by norm_num)
  intro ε hε hε'
  obtain ⟨C,hC,M,hM⟩ := abelianSplit_shell_bound P hε hε'
  refine ⟨C,hC,M,fun m hm => ?_⟩
  rw [(restrictedScore_turn_identity P m).2, identityDeficit, one_mul, sub_sub_sub_cancel_right]
  exact hM m hm

theorem tower_of_restricted_area (P : PlaceChoices)
    (h : CofinalPositiveCellArea (score (restrictedMark P))) :
    DedekindZetaRH Upper ∧ DedekindZetaRH Discriminant23GaloisField := by
  have ha : CofinalPositiveCellArea (score (weight CommutatorField Upper)) :=
    (cofinalPositiveCellArea_congr (fun _ hm => ChannelField.restricted_score P hm)).mp h
  have hr : DedekindZetaRH Upper := ChannelField.field_of_area Upper ha
  let e : Sextic →ₐ[ℚ] Upper := sexticInUpper.val.comp
    (sexticEquiv.trans sexticInUpperEquiv.symm).toAlgHom
  exact ⟨hr, dedekindZetaRH_of_galois_embedding Sextic Upper e hr⟩

theorem tower_of_turnExcess (P : PlaceChoices) (h : CofinalPositiveCellArea (turnExcess P)) :
    DedekindZetaRH Upper ∧ DedekindZetaRH Discriminant23GaloisField :=
  tower_of_restricted_area P ((cofinal_iff_turnExcess P).mpr h)

theorem tower_of_identityDeficit (P : PlaceChoices) (h : CofinalPositiveCellArea (identityDeficit P)) :
    DedekindZetaRH Upper ∧ DedekindZetaRH Discriminant23GaloisField :=
  tower_of_restricted_area P ((cofinal_iff_identityDeficit P).mpr h)

/-- All three readings exceed the same exponential threshold on each late window. -/
theorem persistent_three_areas_of_tower_failure (P : PlaceChoices)
    (h : ¬ (DedekindZetaRH Upper ∧ DedekindZetaRH Discriminant23GaloisField)) :
    ∃ κ : ℝ, 0 < κ ∧ κ < 1/2 ∧ ∀ δ > (0:ℝ), ∃ t : ℝ, ∀ U ≥ t,
      0 ≤ U ∧
      exp (κ*U) < positiveAreaCellSum (score (restrictedMark P)) (1/2) U ((1+δ)*U) ∧
      exp (κ*U) < positiveAreaCellSum (turnExcess P) (1/2) U ((1+δ)*U) ∧
      exp (κ*U) < positiveAreaCellSum (identityDeficit P) (1/2) U ((1+δ)*U) := by
  obtain ⟨a,ha,ha',A⟩ := (not_cofinal_iff_persistent_excess _).mp (mt (tower_of_restricted_area P) h)
  obtain ⟨b,hb,_,B⟩ := (not_cofinal_iff_persistent_excess _).mp (mt (tower_of_turnExcess P) h)
  obtain ⟨c,hc,_,C⟩ := (not_cofinal_iff_persistent_excess _).mp (mt (tower_of_identityDeficit P) h)
  let κ := min a (min b c)
  have ka : κ ≤ a := min_le_left _ _
  have kb : κ ≤ b := (min_le_right _ _).trans (min_le_left _ _)
  have kc : κ ≤ c := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨κ, lt_min ha (lt_min hb hc), ka.trans_lt ha', fun δ hδ => ?_⟩
  obtain ⟨x,hx⟩ := A δ hδ
  obtain ⟨y,hy⟩ := B δ hδ
  obtain ⟨z,hz⟩ := C δ hδ
  refine ⟨max x (max y z), fun U hU => ?_⟩
  obtain ⟨h₁,h₂,h₃⟩ := (show x ≤ U ∧ y ≤ U ∧ z ≤ U by simpa only [max_le_iff] using hU)
  obtain ⟨hu,hs⟩ := hx U h₁
  have cmp {k : ℝ} (hk : κ ≤ k) : exp (κ*U) ≤ exp (k*U) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right hk hu)
  exact ⟨hu, (cmp ka).trans_lt hs, (cmp kb).trans_lt (hy U h₂).2, (cmp kc).trans_lt (hz U h₃).2⟩

end
end CylinderBand.Twelve

#print axioms CylinderBand.Twelve.cofinal_iff_turnExcess
#print axioms CylinderBand.Twelve.cofinal_iff_identityDeficit
#print axioms CylinderBand.Twelve.tower_of_restricted_area
#print axioms CylinderBand.Twelve.tower_of_turnExcess
#print axioms CylinderBand.Twelve.tower_of_identityDeficit
#print axioms CylinderBand.Twelve.persistent_three_areas_of_tower_failure
