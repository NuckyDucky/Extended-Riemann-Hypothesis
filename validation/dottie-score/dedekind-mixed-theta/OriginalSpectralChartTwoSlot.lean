import SuperZeta.QuarterLine.QuarticTurn
import ArchivedQuarticOrders
import DottieDyadicGeometry

/-! Recover two complex readings through the actual Super Zeta address.
The address is a value of the original continued root sum at `w / 2`. -/

open Complex Metric
open scoped ComplexConjugate

namespace SuperZeta.QuarticTurn

open SuperZeta.QuarticOrderedTurns SuperZeta.StirlingCorrection

private theorem pack_mul_J (a b : ℂ) : pack a b * J = pack (-b) a := by
  apply Quaternion.ext
  all_goals
    first | rw [Quaternion.re_mul] | rw [Quaternion.imI_mul] |
      rw [Quaternion.imJ_mul] | rw [Quaternion.imK_mul]
    simp [pack, J]

/-- The two Hamilton orders recover the upper value. Multiplication by
`j` on the right exposes the lower value to the same orders. -/
theorem recover_field_pair_on_original_chart (A B : ℂ → ℂ) (w : Input) :
    let q := inChart (fun t : Input ↦ pack (A t.val) (B t.val)) (chart w)
    chart.symm (chart w) = w ∧
      (conj (scalar (jk q - kj q) / (2 * I)),
        -conj (scalar (jk (q * J) - kj (q * J)) / (2 * I))) = (A w.val, B w.val) := by
  dsimp only
  refine ⟨same_input w, ?_⟩
  rw [same_reading, pack_mul_J, recover_from_orders, recover_from_orders, neg_neg]

/-- For scale indices at least four and reference heights at least 203,
the full measuring disk lies in the original spectrum chart domain. -/
theorem dottie_disk_mem_original_spectral_chart {T : ℝ} {n : ℕ}
    (hT : 203 ≤ T) (hn : 4 ≤ n) {w : ℂ}
    (hw : w ∈ closedBall (dottieScaledRightCenter T n) (dottieScaledRadius n)) :
    w / 2 ∈ QuarterOriginalUnivalent.strip := by
  have hscale : dottieRingScale n ≤ 1 := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hn
    have hk' : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    calc
      dottieRingScale n = (1 / 2 : ℝ) ^ k := by
        rw [hk, dottieRingScale, pow_add]
        norm_num
        ring
      _ ≤ 1 := hk'
  have hNorm : ‖w - dottieScaledRightCenter T n‖ ≤ dottieScaledRadius n := by
    simpa only [dist_eq_norm] using Metric.mem_closedBall.mp hw
  have hIm : |w.im - (T - 1 / 512)| ≤ dottieScaledRadius n := by
    exact (Complex.abs_im_le_norm _).trans hNorm
  have hlo := (dottieScaledRightDisk_strip hw).1
  have hhi := (dottieScaledRightDisk_real_bounds hw).2
  change (15 / 64 ≤ (w / 2).re ∧ (w / 2).re ≤ 17 / 64) ∧ 101 ≤ (w / 2).im
  simp only [Complex.div_ofNat_re, Complex.div_ofNat_im]
  refine ⟨⟨by linarith, by linarith⟩, ?_⟩
  have hImlo := (abs_le.mp hIm).1
  unfold dottieScaledRadius at hImlo
  linarith

#print axioms recover_field_pair_on_original_chart
#print axioms dottie_disk_mem_original_spectral_chart

end SuperZeta.QuarticTurn
