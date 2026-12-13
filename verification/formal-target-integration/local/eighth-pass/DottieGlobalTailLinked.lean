import DottieHeight31Linked
import DottieCertificateReinforcement
import DedekindCyclicZetaDescent

/-! Restore the global arguments separated from the scoped finite builds.
The weighted coverage and above-31 character tail remain hypotheses.
The three generic proof bodies are preserved from the original scoped
seven-eighths and weighted sources; use the actual linked Hu environment. -/
namespace FieldTarget.EighthPass

open ArtinPrimitiveRootsConjecture Complex Set Metric
open SuperZeta.StirlingCorrection
open scoped ComplexConjugate

theorem dedekindZetaRH_iff_seven_eighths_nonnegative_band
    (K : Type) [Field K] [NumberField K] :
    DedekindZetaRH K ↔ ∀ w : ℂ,
      1 / 2 < w.re → w.re ≤ 7 / 8 → 0 ≤ w.im → mixedThetaContinuation K w ≠ 0 := by
  rw [dedekindZetaRH_iff_strip (mixedThetaContinuation_isDedekind K)]
  constructor
  · intro h w hlo hhi _ hz
    exact (ne_of_gt hlo) (h w (by linarith only [hlo]) (by linarith only [hhi]) hz)
  · intro h
    have hRight (z : ℂ) (hlo : 1 / 2 < z.re) (hhi : z.re < 1) :
        mixedThetaContinuation K z ≠ 0 := by
      by_cases hEdge : (7 / 8 : ℝ) < z.re
      · exact mixedThetaContinuation_ne_zero_above_seven_eighths K hEdge hhi
      · have hBand := le_of_not_gt hEdge
        by_cases hIm : 0 ≤ z.im
        · exact h z hlo hBand hIm
        · intro hz
          have hOne : z ≠ 1 := by
            rintro rfl
            exact lt_irrefl 1 hhi
          have hConj : mixedThetaContinuation K (conj z) = 0 := by
            rw [continuation_conj_argument (mixedThetaContinuation_isDedekind K) hOne,
              hz, map_zero]
          exact h (conj z) (by simpa only [conj_re] using hlo)
            (by simpa only [conj_re] using hBand)
            (by simpa only [conj_im, neg_nonneg] using le_of_not_ge hIm) hConj
    intro w hlo hhi hz
    rcases lt_trichotomy w.re (1 / 2 : ℝ) with hLeft | hLine | hRightOfLine
    · have hRe : (1 - conj w).re = 1 - w.re := by
        simp only [sub_re, one_re, conj_re]
      have h := hRight (1 - conj w) (by rw [hRe]; linarith only [hLeft])
        (by rw [hRe]; linarith only [hlo])
      exact (h (mixedThetaContinuation_reflects K w hlo hhi hz)).elim
    · exact hLine
    · exact (hRight w hRightOfLine hhi hz).elim

theorem dedekindZetaRH_of_completed_weighted_samples_to_seven_eighths
    (K : Type) [Field K] [NumberField K]
    (hCover : HasDottieCompletedWeightedSamplesToSevenEighths K) : DedekindZetaRH K := by
  apply (dedekindZetaRH_iff_seven_eighths_nonnegative_band K).mpr
  intro w hlo hhi hIm
  obtain ⟨l, u, hHeight, hLocal⟩ := hCover w.im hIm
  obtain ⟨ε, hε, hClear⟩ := exists_dedekind_band_clearance
    (mixedThetaContinuation_isDedekind K) l u
  by_cases hNear : w.re - 1 / 2 < ε
  · exact hClear w hHeight hlo (by linarith only [hhi]) hNear
  · obtain ⟨_, hw, hData⟩ := hLocal ε hε w hHeight (by linarith only [le_of_not_gt hNear]) hhi
    exact mixedTheta_ne_zero_of_dottie_weighted_samples K hData (ball_subset_closedBall hw)

theorem dedekindZetaRH_iff_completed_weighted_samples_to_seven_eighths
    (K : Type) [Field K] [NumberField K] :
    DedekindZetaRH K ↔ HasDottieCompletedWeightedSamplesToSevenEighths K := by
  refine ⟨?_, dedekindZetaRH_of_completed_weighted_samples_to_seven_eighths K⟩
  intro hRH t _
  refine ⟨t - 1, t + 1, ⟨by linarith, by linarith⟩, ?_⟩
  intro ε hε w hw hlo hhi
  obtain ⟨n, hi⟩ := dottieScaledRightDisk_inset_covers (by linarith only [hlo, hε])
    (hhi.trans (by norm_num))
  let a : DottieBandRing (t - 1) (t + 1) := ⟨(w.im + 1 / 512, n), by simpa using hw⟩
  refine ⟨a, mem_ball.mpr (hi.trans_lt ?_), ?_⟩
  · change (30 / 2048) * dottieRingScale n < dottieScaledRadius n
    exact mul_lt_mul_of_pos_right (by norm_num) (dottieRingScale_pos n)
  · apply (dottie_completed_weighted_samples_iff_nonzero K a.val.1 a.val.2).mpr
    intro z hz hzZero
    have hStrip := dottieScaledRightDisk_strip hz
    exact (ne_of_gt hStrip.1) (hRH (mixedThetaContinuation K)
      (mixedThetaContinuation_isDedekind K) z (by linarith only [hStrip.1]) hStrip.2 hzZero)

/-- Actual Hu and Dirichlet suppliers plus the finite census reduce the
fixed sextic RH to precisely the remaining upper character strip. -/
theorem sexticRH_iff_character_tail :
    DedekindZetaRH Discriminant23GaloisField ↔ ∀ w : ℂ,
      1 / 2 < w.re → w.re ≤ 7 / 8 → 31 < w.im →
        discriminant23CharacterFold w ≠ 0 := by
  constructor
  · intro h w hlo hhi _ hz
    have h0 : 0 < w.re := by linarith only [hlo]
    have h1 : w.re < 1 := by linarith only [hhi]
    exact (ne_of_gt hlo) (h (mixedThetaContinuation Discriminant23GaloisField)
      (mixedThetaContinuation_isDedekind Discriminant23GaloisField)
      w h0 h1 ((discriminant23_dedekind_zero_iff_base_or_character w h0 h1).mpr (.inr hz)))
  · intro h
    apply (EighthPass.dedekindZetaRH_iff_seven_eighths_nonnegative_band Discriminant23GaloisField).mpr
    intro w hlo hhi him hz
    have h0 : 0 < w.re := by linarith only [hlo]
    have h1 : w.re < 1 := by linarith only [hhi]
    by_cases ht : w.im ≤ 31
    · have habs : |w.im| ≤ 31 := by simpa only [abs_of_nonneg him] using ht
      exact (ne_of_gt hlo) (SixthPass.discriminant23_field_line_through_thirty_one h0 h1 habs hz)
    · rcases (discriminant23_dedekind_zero_iff_base_or_character w h0 h1).mp hz with hb | hc
      · exact (ne_of_gt hlo) ((dedekindZetaRH_iff_strip
          (mixedThetaContinuation_isDedekind (discriminant23QuadraticSubfield : Type))).mp
          linked_discriminant23_base w h0 h1 hb)
      · exact h w hlo hhi (lt_of_not_ge ht) hc

/-- General analytic route. No all-height certificate hypothesis is discharged. -/
theorem all_fields_of_nonabelian_weighted_cover
    (hCover : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      ¬ IsAbelianGalois ℚ L → HasDottieCompletedWeightedSamplesToSevenEighths L)
    (K : Type*) [Field K] [NumberField K] : DedekindZetaRH K := by
  refine dedekindZetaRH_of_all_galois_over_rat (fun L _ _ _ ↦ ?_) K
  by_cases hA : IsAbelianGalois ℚ L
  · let : IsAbelianGalois ℚ L := hA
    exact linked_abelian_result L
  · exact (EighthPass.dedekindZetaRH_iff_completed_weighted_samples_to_seven_eighths L).mpr
      (hCover L hA)

#check @dedekindZetaRH_iff_seven_eighths_nonnegative_band
#check @dedekindZetaRH_of_completed_weighted_samples_to_seven_eighths
#check @dedekindZetaRH_iff_completed_weighted_samples_to_seven_eighths
#check @sexticRH_iff_character_tail
#check @all_fields_of_nonabelian_weighted_cover
#print axioms dedekindZetaRH_iff_seven_eighths_nonnegative_band
#print axioms dedekindZetaRH_of_completed_weighted_samples_to_seven_eighths
#print axioms dedekindZetaRH_iff_completed_weighted_samples_to_seven_eighths
#print axioms sexticRH_iff_character_tail
#print axioms all_fields_of_nonabelian_weighted_cover
end FieldTarget.EighthPass
