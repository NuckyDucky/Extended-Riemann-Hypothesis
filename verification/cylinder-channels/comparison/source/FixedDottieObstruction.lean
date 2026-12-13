import FixedDottieMesh

/-!
# Obstructions to skipping levels and rows

The two statements are about coverage, independent of any zero theorem.
The horizontal obstruction applies even if one can use arbitrary heights.
The vertical one applies at every retained scale and allows arbitrary shifts.
-/

namespace FieldTarget.FixedDottieMesh

open SuperZeta.StirlingCorrection Metric

theorem scale_antitone : Antitone dottieRingScale := by
  intro m n hmn
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hmn)
    (by norm_num)

theorem six_step (n : ℕ) : dottieRingScale n = 64 * dottieRingScale (n+6) := by
  unfold dottieRingScale
  rw [pow_add]
  ring

/-- The vertical line in the gap between levels n and n+6 forces an intermediate
level. Thus the gap of five used by the array is maximal. -/
theorem no_six_gap {m : ℕ} {T : ℝ} {w : ℂ} (n : ℕ)
    (hx : w.re - 1/2 = (127/128) * (dottieRingScale n / 2048))
    (hw : w ∈ closedBall (dottieScaledRightCenter T m) (dottieScaledRadius m)) :
    n < m ∧ m < n + 6 := by
  have hb := dottieScaledRightDisk_real_bounds hw
  have hn := dottieRingScale_pos n
  constructor
  · by_contra! h
    linarith only [scale_antitone h, hx, hb.1, hn]
  · by_contra! h
    linarith only [scale_antitone h, hx, hb.2, hn, six_step n]

theorem sixth_stride_misses {s : ℕ} (hs : 6 ≤ s) (j : ℕ) (T y : ℝ) :
    (⟨1/2 + 127/16384, y⟩ : ℂ) ∉
      closedBall (dottieScaledRightCenter T (s*j)) (dottieScaledRadius (s*j)) := by
  intro hw
  have h := no_six_gap 0 (by norm_num [dottieRingScale]) hw
  cases j with
  | zero => simp at h
  | succ j => rw [Nat.mul_succ] at h; omega

/-- On this line only level k can contribute. Its allowable vertical error is
at most √61 units, strictly less than eight. -/
theorem forced_row {k l : ℕ} {T : ℝ} {w : ℂ}
    (hx : w.re - 1/2 = 2 * tick k)
    (hw : w ∈ closedBall (dottieScaledRightCenter T (5*l)) (dottieScaledRadius (5*l))) :
    l = k ∧ (w.im - (T - 1/512))^2 ≤ 61 * tick k ^ 2 := by
  have hb := dottieScaledRightDisk_real_bounds hw
  have ht := tick_pos k
  have he : l = k := by
    rcases lt_trichotomy l k with h | h | h
    · have hmono : tick k ≤ tick (l+1) :=
        div_le_div_of_nonneg_right (scale_antitone (by omega : 5*(l+1) ≤ 5*k)) (by norm_num)
      have hlo : tick l ≤ w.re - 1/2 := hb.1
      linarith only [hlo, tick_next l, hmono, hx, ht]
    · exact h
    · have hmono : tick l ≤ tick (k+1) :=
        div_le_div_of_nonneg_right (scale_antitone (by omega : 5*(k+1) ≤ 5*l)) (by norm_num)
      have hhi : w.re - 1/2 ≤ 63 * tick l := by unfold tick; linarith only [hb.2]
      linarith only [hhi, tick_next k, hmono, hx, ht]
  subst l
  refine ⟨rfl, ?_⟩
  have hd := mem_closedBall.mp hw
  rw [radius_eq] at hd
  have hd2 := (sq_le_sq₀ dist_nonneg (by positivity)).mpr hd
  rw [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at hd2
  have hx' : (dottieScaledRightCenter T (5*k)).re = 1/2 + 32 * tick k :=
    center_re k 0
  rw [hx', show w.re - (1/2 + 32*tick k) = -30 * tick k by linarith only [hx],
    show (dottieScaledRightCenter T (5*k)).im = T - 1/512 from rfl] at hd2
  nlinarith only [hd2]

/-- A row gap of sixteen fails even with independent shifts on each level. -/
theorem gap_sixteen_misses {k l : ℕ} {T : ℝ} (y : ℝ)
    (hgap : l = k → T - 1/512 ≤ y ∨ y + 16*tick k ≤ T - 1/512) :
    (⟨1/2 + 2*tick k, y + 8*tick k⟩ : ℂ) ∉
      closedBall (dottieScaledRightCenter T (5*l)) (dottieScaledRadius (5*l)) := by
  intro hw
  have h := forced_row (k := k) (by simp) hw
  have ht := tick_pos k
  have hd : (8*tick k)^2 ≤ (y + 8*tick k - (T - 1/512))^2 := by
    apply sq_le_sq.mpr
    rw [abs_of_pos (by positivity : 0 < 8*tick k)]
    rcases hgap h.1 with h₁ | h₂
    · apply le_trans _ (le_abs_self _); linarith only [h₁]
    · apply le_trans _ (neg_le_abs _); linarith only [h₂]
  have h' : (y + 8*tick k - (T - 1/512))^2 ≤ 61 * tick k ^ 2 := h.2
  nlinarith only [h', hd, sq_pos_of_pos ht]

end FieldTarget.FixedDottieMesh

#print axioms FieldTarget.FixedDottieMesh.scale_antitone
#print axioms FieldTarget.FixedDottieMesh.six_step
#print axioms FieldTarget.FixedDottieMesh.no_six_gap
#print axioms FieldTarget.FixedDottieMesh.sixth_stride_misses
#print axioms FieldTarget.FixedDottieMesh.forced_row
#print axioms FieldTarget.FixedDottieMesh.gap_sixteen_misses
