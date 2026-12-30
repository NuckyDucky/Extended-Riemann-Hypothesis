import GreenMixField
import GreenMixGerm
import Batteries.Tactic.OpenPrivate
import DedekindCenteredPrimeArea

noncomputable section
namespace GreenMix
open ArtinPrimitiveRootsConjecture FieldTarget DyadicPrimeWindow GreenTower Filter Finset
open scoped Topology Classical
open private FieldTarget.exists_entire_riemannZeta_sub_pole
  FieldTarget.centeredPrime_poleData FieldTarget.fieldCoeff FieldTarget.fieldCoeff_le
  from DedekindCenteredPrimeArea

theorem spectrum (F : Type) [Field F] [NumberField F] [IsGalois ℚ F] :
    ∃ (Z Φ : ℂ → ℂ) (P : Set ℂ), IsDedekindZeta F Z ∧
      Deduction.PoleData (logWindow (centeredDedekindPrimeScore F) (1/2)) Φ P ∧
      (∀ w : ℂ, 1/2 < w.re → w.re < 1 → Z w = 0 → w - ((1/2:ℝ):ℂ) ∈ P) ∧
      ∀ z ∈ P, ∃ m : ℝ, 0 < m ∧ Part Φ z ((m:ℂ)*multiplier (z+((1/2:ℝ):ℂ))) := by
  obtain ⟨W,hW,_⟩ := exists_dedekind_continuation_with_reflection F
  obtain ⟨R,hRd,hR⟩ := exists_entire_dedekind_regularization hW
  obtain ⟨A,hAd,hAe⟩ := FieldTarget.exists_entire_riemannZeta_sub_pole
  have hp := FieldTarget.centeredPrime_poleData F hW hRd hR hAd hAe
  refine ⟨W,_,_,hW,hp,?_,?_⟩
  · intro w hw h1 he
    have hw1 : w ≠ 1 := by rintro rfl; norm_num at h1
    refine ⟨?_,?_⟩
    · simp only [Complex.sub_re,Complex.ofReal_re]; linarith
    · rw [sub_add_cancel,hR w hw1,he,mul_zero]
  intro z hz
  have hr : R (z + ((1/2:ℝ):ℂ)) = 0 := hz.2
  have hz0 : 0 < z.re := hz.1
  have hRne : R 2 ≠ 0 := by
    rw [hR 2 (by norm_num), hW.2 2 (by norm_num)]
    exact mul_ne_zero (by norm_num)
      (dedekindZeta_ne_zero_and_numberFieldMangoldt_hasSum F (by norm_num)).1
  have hfinite : analyticOrderAt R (z + ((1/2:ℝ):ℂ)) ≠ ⊤ := by
    have hAn : AnalyticOnNhd ℂ R Set.univ := fun s _ => hRd.analyticAt s
    refine hAn.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ
      (Set.mem_univ (2:ℂ)) (Set.mem_univ _) ?_
    exact fun ht => hRne (analyticOrderAt_eq_top.mp ht).self_of_nhds
  have hAZ : AnalyticOnNhd ℂ A {s : ℂ | 1/2 < s.re} := fun s _ => hAd.analyticAt s
  have hQ := (hAZ.add (RationalPrimePowers.correction_analyticOnNhd
    (Nat.cast_nonneg _) (FieldTarget.fieldCoeff_le F))).neg
  have hin : 1/2 < (z + ((1/2:ℝ):ℂ)).re := by
    simp only [Complex.add_re,Complex.ofReal_re]; linarith
  obtain ⟨hne,_,H,hH,hEq⟩ := correctedTransform_shift_principal_part
    (z := z) (a := 1/2) (by linarith : 0 < (z + ((1/2:ℝ):ℂ)).re)
    (hRd.analyticAt _) hr hfinite (hQ _ hin)
  have hn : analyticOrderNatAt R (z + ((1/2:ℝ):ℂ)) ≠ 0 := by
    intro h
    exact hne (by rw [h,Nat.cast_zero,zero_mul])
  refine ⟨(analyticOrderNatAt R (z + ((1/2:ℝ):ℂ)) : ℝ),
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn),H,hH,?_⟩
  filter_upwards [hEq] with s hs
  simpa only [Complex.ofReal_natCast] using hs

#print axioms spectrum
end GreenMix
