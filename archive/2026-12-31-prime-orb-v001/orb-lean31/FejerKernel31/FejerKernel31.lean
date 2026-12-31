import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
namespace PrimeOrb.Fejer31
open Real Finset

def D (L : ℕ) (t : ℝ) : ℝ :=
  ∑ p ∈ range L, ∑ q ∈ range L, Real.cos (((p:ℝ)-(q:ℝ))*t)

theorem D_zero (L : ℕ) : D L 0 = (L:ℝ)^2 := by
  simp [D,sq]

theorem D_even (L : ℕ) (t : ℝ) : D L (-t) = D L t := by
  simp [D,mul_neg]

private def F (t : ℝ) (p q : ℕ) := cos (((p:ℝ)-(q:ℝ))*t)

private theorem stencil (t : ℝ) (p q : ℕ) :
    (2-2*cos t)*F t p q =
      (F t (p+1) (q+1)-F t p (q+1)) - (F t (p+1) q-F t p q) := by
  unfold F
  push_cast
  rw [show ((p:ℝ)+1-(q+1))*t = (p-q:ℝ)*t by ring,
    show ((p:ℝ)-(q+1))*t = (p-q:ℝ)*t-t by ring,
    show ((p:ℝ)+1-q)*t = (p-q:ℝ)*t+t by ring,
    cos_sub,cos_add]
  ring

/-- Telescoping on the square keeps the formula valid at removable points. -/
theorem D_identity (L : ℕ) (t : ℝ) :
    sin (t/2)^2 * D L t = sin (L*t/2)^2 := by
  have e : (2-2*cos t) * D L t = 2-2*cos (L*t) := by
    change (2-2*cos t) * (∑ p ∈ range L, ∑ q ∈ range L, F t p q) = _
    rw [mul_sum]
    have row (p : ℕ) : (2-2*cos t)*(∑ q ∈ range L, F t p q) =
        (F t (p+1) L-F t p L) - (F t (p+1) 0-F t p 0) := by
      rw [mul_sum]
      simp_rw [stencil]
      exact sum_range_sub (fun q => F t (p+1) q-F t p q) L
    simp_rw [row]
    rw [sum_sub_distrib,sum_range_sub (fun p => F t p L),sum_range_sub (fun p => F t p 0)]
    simp [F,neg_mul]
    <;> ring
  have hh (x : ℝ) : 2-2*cos x = 4*sin (x/2)^2 := by
    have h := cos_two_mul_eq_one_sub (x/2)
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h
    rw [h]
    ring
  rw [hh,hh] at e
  linarith

theorem D_bound (L : ℕ) {t : ℝ} (h : 0 < |t|) (ht : |t| ≤ π) :
    |D L t| ≤ π^2 / |t|^2 := by
  have he : D L |t| = D L t := by
    rcases le_total 0 t with hp|hn
    · rw [abs_of_nonneg hp]
    · rw [abs_of_nonpos hn,D_even]
  have hs := Real.mul_le_sin (show 0 ≤ |t|/2 by positivity) (by linarith)
  rw [show 2/π*(|t|/2) = |t|/π by ring] at hs
  have hπ := Real.pi_pos
  have hd : (|t|/π)^2 * |D L t| ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hs 2)
      (abs_nonneg _)).trans ?_
    rw [← he,← abs_of_nonneg (sq_nonneg (sin (|t|/2))),← abs_mul,D_identity,
      abs_of_nonneg (sq_nonneg _)]
    exact Real.sin_sq_le_one _
  rw [div_pow,div_mul_eq_mul_div,(div_le_iff₀ (by positivity : 0 < π^2)),one_mul] at hd
  rw [le_div_iff₀ (by positivity : 0 < |t|^2),mul_comm]
  exact hd

#print axioms D_zero
#print axioms D_even
#print axioms D_identity
#print axioms D_bound
end PrimeOrb.Fejer31
end

