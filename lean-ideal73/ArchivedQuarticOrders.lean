import ArchivedQuarticTotal
import QuarticHamilton

namespace SuperZeta.QuarticOrderedTurns
noncomputable section
open scoped ComplexConjugate Quaternion

theorem J_and_K_square : J * J = -1 ∧ K * K = -1 := by
  constructor <;> apply Quaternion.ext
  all_goals
    first | rw [Quaternion.re_mul] | rw [Quaternion.imI_mul] |
      rw [Quaternion.imJ_mul] | rw [Quaternion.imK_mul]
    norm_num [J, K]

private theorem j_reading_k (a b : ℂ) : (J * pack a b).imK = -a.im := by
  rw [Quaternion.imK_mul]
  simp [J, pack]

open QuarticModel SuperZeta.StirlingCorrection

def paintedReading (w ink : ℂ) : Quaternion ℝ :=
  pack (archivedMellin w) (HiddenQuarticQuaternion.total w) + pack 0 ink

private theorem paintedReading_eq (w ink : ℂ) :
    paintedReading w ink = pack (archivedMellin w) (HiddenQuarticQuaternion.total w+ink) := by
  exact pack_add_ink _ _ _

/-- The signed boundary margin persists in the original Hamilton ordering
at each ring input and its mirror, for every label painted in the j,k slot. -/
theorem dottie_ring_painted_orders_of_replay {S : ℝ} (hS : 0 < S) (H : ℂ → ℂ)
    (model : ∀ w ∈ Metric.sphere (archivedRightCenter dottieHeight) (31/2048),
      (H w).im ≤ -(190*((w.re-1/2)*S)))
    (tail : ∀ w ∈ Metric.sphere (archivedRightCenter dottieHeight) (31/2048),
      (archivedMellin w / (archivedDottieCompletionScale : ℂ)-H w).im ≤ 189*((w.re-1/2)*S))
    {w : ℂ} (hw : w ∈ archivedDottieRightRing) (ink inkMirror : ℂ) :
    let q := paintedReading w ink
    let qm := paintedReading (1-conj w) inkMirror
    0 < (J*q).imK ∧ (J*qm).imK < 0 ∧ jk q ≠ kj q ∧ jk qm ≠ kj qm := by
  have hs := archivedDottieRing_exclusion_of_normalized_remainder
    archivedDottieCompletionScale_pos hS H model tail hw
  have hp : 0 < archivedDottieCompletionScale*S/2048 :=
    div_pos (mul_pos archivedDottieCompletionScale_pos hS) (by norm_num)
  dsimp only
  simp only [paintedReading_eq, j_reading_k]
  refine ⟨by linarith [hs.1], by linarith [hs.2.1], ?_, ?_⟩
  · intro eq
    have hf := hs.1
    rw [(order_eq_iff _ _).mp eq, Complex.zero_im] at hf
    linarith
  · intro eq
    have hf := hs.2.1
    rw [(order_eq_iff _ _).mp eq, Complex.zero_im] at hf
    linarith

#print axioms J_and_K_square
#print axioms order_difference_after_paint
#print axioms recover_from_orders
#print axioms dottie_ring_painted_orders_of_replay

end
end SuperZeta.QuarticOrderedTurns
