import DottieDyadicGeometry
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp

/-!
# A fixed, sparse array of Dottie disks

Only indices 0, 5, 10, ... are used. The unit at level k is 1/(128·32^k).
In units of that level, the center is (32, 15j) relative to 1/2 and the
radius is 31. The division of the horizontal interval at 64/33 balances
the two extreme horizontal errors on successive levels.
-/

namespace FieldTarget.FixedDottieMesh

open SuperZeta.StirlingCorrection Metric

noncomputable section

def tick (k : ℕ) : ℝ := dottieRingScale (5 * k) / 2048

def height (k j : ℕ) : ℝ := 15 * j * tick k + 1 / 512

theorem tick_pos (k : ℕ) : 0 < tick k :=
  div_pos (dottieRingScale_pos _) (by norm_num)

theorem tick_eq (k : ℕ) : tick k = 1 / (128 * (32 : ℝ) ^ k) := by
  unfold tick dottieRingScale
  rw [pow_mul, show (1 / 2 : ℝ) ^ 5 = 1 / 32 by norm_num, one_div_pow]
  ring

theorem tick_next (k : ℕ) : tick k = 32 * tick (k+1) := by
  rw [tick_eq, tick_eq, pow_succ]
  ring

theorem radius_eq (k : ℕ) : dottieScaledRadius (5*k) = 31 * tick k := by
  unfold dottieScaledRadius tick
  ring

theorem center_re (k j : ℕ) :
    (dottieScaledRightCenter (height k j) (5*k)).re = 1/2 + 32 * tick k := by
  change 1/2 + dottieRingScale (5*k) / 64 = _
  unfold tick
  ring

theorem center_im (k j : ℕ) :
    (dottieScaledRightCenter (height k j) (5*k)).im = 15 * j * tick k := by
  change height k j - 1/512 = _
  unfold height
  ring

theorem distance_sq (w : ℂ) (k j : ℕ) :
    dist w (dottieScaledRightCenter (height k j) (5*k)) ^ 2 =
      (w.re - 1/2 - 32*tick k)^2 + (w.im - 15*j*tick k)^2 := by
  rw [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply,
    Complex.sub_re, Complex.sub_im, center_re, center_im]
  ring

/-- The least level that works for the real part also bounds the workload. -/
theorem select_level {x : ℝ} {N : ℕ}
    (hmin : (64/33) * tick N ≤ x) (hmax : x ≤ 16/33) :
    ∃ k ≤ N, |x - 32 * tick k| ≤ (992/33) * tick k := by
  classical
  have hex : ∃ k : ℕ, (64/33) * tick k ≤ x := ⟨N, hmin⟩
  refine ⟨Nat.find hex, Nat.find_min' hex hmin, abs_le.mpr ⟨?_, ?_⟩⟩
  · linarith only [Nat.find_spec hex]
  · cases hk : Nat.find hex with
    | zero => rw [tick_eq]; norm_num; linarith only [hmax]
    | succ k =>
      have hprev := lt_of_not_ge (Nat.find_min hex (show k < Nat.find hex by omega))
      rw [tick_next k] at hprev
      linarith only [hprev]

/-- The nearest row on this level, with ties rounded upward. -/
theorem select_row {y : ℝ} (hy : 0 ≤ y) (k : ℕ) :
    ∃ j : ℕ, (j : ℝ) ≤ y / (15 * tick k) + 1/2 ∧
      |y - 15 * j * tick k| ≤ 15/2 * tick k := by
  have ht := tick_pos k
  have hpos : 0 < 15 * tick k := by positivity
  let t := y / (15 * tick k) + 1/2
  have hlo := Nat.floor_le (show 0 ≤ t by unfold t; positivity)
  have hhi := Nat.lt_floor_add_one t
  refine ⟨⌊t⌋₊, hlo, abs_le.mpr ⟨?_, ?_⟩⟩
  · have h := (le_div_iff₀ hpos).mp
      (show (⌊t⌋₊ : ℝ) - 1/2 ≤ y / (15 * tick k) by exact sub_le_iff_le_add.mpr hlo)
    linarith only [h]
  · have h := (div_lt_iff₀ hpos).mp
      (show y / (15 * tick k) < (⌊t⌋₊ : ℝ) + 1/2 by unfold t at hhi ⊢; linarith only [hhi])
    linarith only [h]

/-- At least one square unit of slack below the squared radius 961. -/
theorem slack {w : ℂ} {k j : ℕ}
    (hx : |w.re - 1/2 - 32 * tick k| ≤ (992/33) * tick k)
    (hy : |w.im - 15 * j * tick k| ≤ 15/2 * tick k) :
    dist w (dottieScaledRightCenter (height k j) (5*k)) ^ 2 ≤ 960 * tick k ^ 2 := by
  have ht := tick_pos k
  rw [distance_sq]
  have h₁ := sq_le_sq.mpr (hx.trans (le_abs_self _))
  have h₂ := sq_le_sq.mpr (hy.trans (le_abs_self _))
  nlinarith only [h₁, h₂, sq_nonneg (tick k)]

theorem inside {w : ℂ} {k j : ℕ}
    (hw : dist w (dottieScaledRightCenter (height k j) (5*k)) ^ 2 ≤ 960 * tick k ^ 2) :
    w ∈ ball (dottieScaledRightCenter (height k j) (5*k)) (dottieScaledRadius (5*k)) := by
  have ht := tick_pos k
  rw [mem_ball, radius_eq]
  apply (sq_lt_sq₀ dist_nonneg (by positivity)).mp
  nlinarith only [hw, sq_pos_of_pos ht]

end
end FieldTarget.FixedDottieMesh

#print axioms FieldTarget.FixedDottieMesh.tick_pos
#print axioms FieldTarget.FixedDottieMesh.tick_eq
#print axioms FieldTarget.FixedDottieMesh.tick_next
#print axioms FieldTarget.FixedDottieMesh.radius_eq
#print axioms FieldTarget.FixedDottieMesh.center_re
#print axioms FieldTarget.FixedDottieMesh.center_im
#print axioms FieldTarget.FixedDottieMesh.distance_sq
#print axioms FieldTarget.FixedDottieMesh.select_level
#print axioms FieldTarget.FixedDottieMesh.select_row
#print axioms FieldTarget.FixedDottieMesh.slack
#print axioms FieldTarget.FixedDottieMesh.inside
