import GreenMixBasic
import Batteries.Tactic.OpenPrivate
import DedekindCenteredPrimeArea

noncomputable section
namespace GreenMix
open ArtinPrimitiveRootsConjecture FieldTarget DyadicPrimeWindow GreenTower Filter Finset
open scoped Topology Classical
open private FieldTarget.exists_entire_riemannZeta_sub_pole
  FieldTarget.centeredPrime_poleData FieldTarget.fieldCoeff FieldTarget.fieldCoeff_le
  from DedekindCenteredPrimeArea

variable {K : Type*} [Field K] [NumberField K]

theorem field {Z : ℂ → ℂ} (hZ : IsDedekindZeta K Z) {w : ℂ}
    (hw : 1/2 < w.re) (h1 : w.re < 1) (hz : Z w = 0) (E : Over K) :
    ∃ (Φ : ℂ → ℂ) (P : Set ℂ),
      Deduction.PoleData (logWindow (centeredDedekindPrimeScore E.M) (1/2)) Φ P ∧
      (w - ((1/2:ℝ):ℂ)) ∈ P ∧ ∃ m : ℝ, 0 < m ∧ ∃ H : ℂ → ℂ,
        AnalyticAt ℂ H (w - ((1/2:ℝ):ℂ)) ∧
        ∀ᶠ s in 𝓝[≠] (w - ((1/2:ℝ):ℂ)),
          Φ s = ((m:ℂ) * multiplier w) / (s - (w - ((1/2:ℝ):ℂ))) + H s := by
  obtain ⟨W,hW,_⟩ := exists_dedekind_continuation_with_reflection E.M
  have he := inherited E.M E.emb hZ hW (by linarith : 0 < w.re) h1 hz
  obtain ⟨R,hRd,hR⟩ := exists_entire_dedekind_regularization hW
  obtain ⟨A,hAd,hAe⟩ := FieldTarget.exists_entire_riemannZeta_sub_pole
  have hp := FieldTarget.centeredPrime_poleData E.M hW hRd hR hAd hAe
  let z := w - ((1/2:ℝ):ℂ)
  have ez : z + ((1/2:ℝ):ℂ) = w := sub_add_cancel _ _
  have hw1 : w ≠ 1 := by rintro rfl; norm_num at h1
  have hr : R (z + ((1/2:ℝ):ℂ)) = 0 := by rw [ez,hR w hw1,he,mul_zero]
  refine ⟨_,_,hp,⟨?_,hr⟩,?_⟩
  · simp only [Complex.sub_re,Complex.ofReal_re]; linarith
  have hRne : R 2 ≠ 0 := by
    rw [hR 2 (by norm_num), hW.2 2 (by norm_num)]
    exact mul_ne_zero (by norm_num)
      (dedekindZeta_ne_zero_and_numberFieldMangoldt_hasSum E.M (by norm_num)).1
  have hfinite : analyticOrderAt R (z + ((1/2:ℝ):ℂ)) ≠ ⊤ := by
    have hAn : AnalyticOnNhd ℂ R Set.univ := fun s _ => hRd.analyticAt s
    refine hAn.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ
      (Set.mem_univ (2:ℂ)) (Set.mem_univ _) ?_
    exact fun ht => hRne (analyticOrderAt_eq_top.mp ht).self_of_nhds
  have hAZ : AnalyticOnNhd ℂ A {s : ℂ | 1/2 < s.re} := fun s _ => hAd.analyticAt s
  have hQ := (hAZ.add (RationalPrimePowers.correction_analyticOnNhd
    (Nat.cast_nonneg _) (FieldTarget.fieldCoeff_le E.M))).neg
  have hin : 1/2 < (z + ((1/2:ℝ):ℂ)).re := by rwa [ez]
  obtain ⟨hne,_,H,hH,hEq⟩ := correctedTransform_shift_principal_part
    (z := z) (a := 1/2) (by linarith : 0 < (z + ((1/2:ℝ):ℂ)).re)
    (hRd.analyticAt _) hr hfinite (hQ _ hin)
  have hn : analyticOrderNatAt R (z + ((1/2:ℝ):ℂ)) ≠ 0 := by
    intro h
    exact hne (by rw [h,Nat.cast_zero,zero_mul])
  refine ⟨(analyticOrderNatAt R (z + ((1/2:ℝ):ℂ)) : ℝ),
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn),H,hH,?_⟩
  filter_upwards [hEq] with s hs
  simpa only [ez,Complex.ofReal_natCast] using hs

theorem field_area (S : Finset (Over K)) :
    ∀ᶠ a : ℝ in atTop, ∀ δ : ℝ, 0 < δ → ∀ l : Over K → ℝ,
      area (fun x => ∑ E ∈ S, l E * logWindow (centeredDedekindPrimeScore E.M) (1/2) x)
        a ((1+δ)*a) =
      GreenFieldEnergy.pos (fun i => ∑ E ∈ S, l E * centeredSplitPrimeCellScore E.M i)
        a ((1+δ)*a) := by
  let D (E : Over K) := 2 * (NumberField.discr E.M).natAbs
  filter_upwards [eventually_ge_atTop ((S.sup D : ℕ) : ℝ)] with a ha
  intro δ hd l
  have ha0 := (Nat.cast_nonneg _).trans ha
  have hfloor : S.sup D ≤ ⌊Real.exp a⌋₊ :=
    Nat.le_floor (ha.trans (by linarith [Real.add_one_le_exp a]))
  let b := fun n => ∑ E ∈ S, l E * centeredDedekindPrimeScore E.M n
  have lin : (fun x => ∑ E ∈ S, l E * logWindow (centeredDedekindPrimeScore E.M) (1/2) x) =
      logWindow b (1/2) := by
    funext x
    simp only [logWindow,window_eq_sum _ (Real.exp_pos x).le,b,← mul_assoc,← sum_mul]
    congr 1
    simp only [mul_sum]
    exact sum_comm
  rw [lin]
  have hh := positiveAreaCellSum_eq_windowPositiveArea b
    (by norm_num : (0:ℝ)<1/2) ha0 hd.le
  simp only [windowPositiveArea,zero_mul,neg_zero,Real.exp_zero,mul_one] at hh
  unfold area
  rw [← hh]
  unfold GreenFieldEnergy.pos positiveAreaCellSum
  refine sum_congr rfl fun m hm => ?_
  have he : ∑ n ∈ cellIndices m, b n =
      ∑ E ∈ S, l E * centeredSplitPrimeCellScore E.M m := by
    unfold b
    rw [sum_comm]
    refine sum_congr rfl fun E hE => ?_
    rw [← mul_sum,centeredDedekindPrimeCellSum_eq_splitPrimeCellScore E.M
      (((Finset.le_sup hE : D E ≤ S.sup D).trans hfloor).trans (mem_Ico.mp hm).1)]
  dsimp only
  rw [he]

#print axioms field
#print axioms field_area
end GreenMix
