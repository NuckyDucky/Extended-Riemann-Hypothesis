import DedekindWeightedDottieCompleteness

namespace FieldTarget

open ArtinPrimitiveRootsConjecture Complex Filter MeasureTheory Metric Set
open DedekindZetaZeroFree.AbelianQuotient SuperZeta.StirlingCorrection

theorem weighted_dottie_cover_forward_audit
    (K : Type) [Field K] [NumberField K] :
    DedekindZetaRH K → HasDottieCompletedWeightedSamplesToSevenEighths K := by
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

#print axioms weighted_dottie_cover_forward_audit

end FieldTarget
