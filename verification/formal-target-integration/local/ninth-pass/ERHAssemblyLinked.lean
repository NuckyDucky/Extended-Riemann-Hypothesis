import Exploratory.ERHFieldOverlap
import ERHPoleResidue
import DedekindZetaRegularization
import DedekindZetaZeroFree.Main

/-! Exact final-target assembly. Reuse the original mixed-theta continuation,
regularization, comparison/assembly proofs, and the accepted compatibility
provider for the punctured right half-plane. The global strip-zero proposition
remains an explicit hypothesis. -/
namespace FieldTarget.NinthPass
open ArtinPrimitiveRootsConjecture Complex

theorem regularized_field_data (F : Type) [Field F] [NumberField F] :
    ∃ P Z : ℂ → ℂ, IsDedekindZeta F P ∧ Differentiable ℂ Z ∧
      (∀ s : ℂ, s ≠ 1 → Z s = (s - 1) * P s) ∧
      (∀ s : ℂ, 1 ≤ s.re → Z s ≠ 0) := by
  obtain ⟨P, hP, _⟩ := exists_dedekind_continuation_with_mixedTheta F
  obtain ⟨W, hWd, hWs, hfree⟩ := DedekindZetaZeroFree.dedekindZeta_ne_zero F
  obtain ⟨Z, hZ, hreg⟩ := exists_entire_dedekind_regularization hP
  have hmatch : ∀ s : ℂ, 1 < s.re →
      Z s = (s - 1) * NumberField.dedekindZeta F s := by
    intro s hs
    have hne : s ≠ 1 := by rintro rfl; norm_num at hs
    rw [hreg s hne, hP.2 s hs]
  refine ⟨P, Z, hP, hZ, hreg,
    FormalTargetSeventhPass.regularized_closed_right_nonzero F Z hZ hmatch ?_⟩
  intro s hs hne
  rw [hreg s hne]
  have hb : (31 / 32 : ℝ) < s.re := by linarith only [hs]
  exact mul_ne_zero (sub_ne_zero.mpr hne)
    (continuation_ne_zero_above hP ⟨hWd, hWs⟩ hfree hb hne)

theorem supplied_erh_iff_all_field_rh :
    ExtendedRiemannHypothesis.Statement ↔
      ∀ (F : Type) [Field F] [NumberField F], DedekindZetaRH F := by
  constructor
  · intro h F _ _
    exact FormalTargetResearch.field_rh_of_supplied_erh h F
  · intro h
    apply FormalTargetResearch.supplied_erh_of_field_data
    intro F _ _
    obtain ⟨P, Z, hP, hZ, hreg, hright⟩ := regularized_field_data F
    exact ⟨P, Z, hP, h F, hZ, hreg, hright⟩

#check @regularized_field_data
#check @supplied_erh_iff_all_field_rh
#print axioms regularized_field_data
#print axioms supplied_erh_iff_all_field_rh
end FieldTarget.NinthPass
