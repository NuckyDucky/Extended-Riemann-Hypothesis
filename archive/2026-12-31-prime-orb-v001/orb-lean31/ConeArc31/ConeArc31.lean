import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PrimeOrb.ConeArc31
open Real

private theorem chord {a x : ℝ} (ha : 0 ≤ a) (h : a ≤ x) (h' : x ≤ π-a) :
    0.63*a ≤ sin x := by
  have hc : 0.63 ≤ 2/π := (le_div_iff₀ pi_pos).mpr (by linarith [pi_lt_d2])
  have hl (u : ℝ) (hu : a ≤ u) (hu' : u ≤ π/2) : 0.63*a ≤ sin u :=
    (mul_le_mul hc hu ha (by positivity)).trans (Real.mul_le_sin (ha.trans hu) hu')
  rcases le_total x (π/2) with hx|hx
  · exact hl x h hx
  · rw [← sin_pi_sub x]
    exact hl _ (by linarith) (by linarith)

private theorem reflect (x : ℝ) : sin (14*π-x) = -sin x := by
  rw [show 14*π = (7:ℕ)*(2*π) by push_cast; ring]
  exact sin_nat_mul_two_pi_sub x 7

theorem arc {k r h t v : ℝ} (hk : 13.84 ≤ k ∧ k ≤ 13.85) (hr : 8.99 ≤ r)
    (hh : h ≤ 0.01) (hv : π ≤ v ∧ k*v ≤ 14*π) (he : h ≤ r*sin v - sin (k*v))
    (ht : 0.18 ≤ t ∧ t ≤ v) : h ≤ r*sin t - sin (k*t) := by
  have hk0 : 0 ≤ k := by linarith [hk.1]
  have hr0 : 0 ≤ r := by linarith
  have hp := pi_gt_d2
  rcases le_total t (π-0.18) with h1|h1
  · have hx := chord (by norm_num : (0:ℝ) ≤ 0.18) ht.1 h1
    have hprod := mul_le_mul hr hx (by norm_num) hr0
    linarith [Real.sin_le_one (k*t)]
  rcases le_total t π with h2|h2
  · have lo : 13*π+0.1 ≤ k*t := by
      linarith [mul_le_mul hk.1 h1 (by linarith) hk0]
    have hi : k*t ≤ 14*π-0.1 := by
      linarith [mul_le_mul hk.2 h2 (by linarith [ht.1]) (by norm_num)]
    have hx := chord (a := 0.1) (x := 14*π-k*t) (by norm_num) (by linarith) (by linarith)
    rw [reflect] at hx
    have hs := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1] : 0 ≤ t) h2
    linarith [mul_nonneg hr0 hs]
  · have h3 : v ≤ π+π/2 := by
      linarith [mul_le_mul_of_nonneg_right hk.1 (by linarith [hv.1] : 0 ≤ v),hv.2]
    have hs : sin v ≤ sin t := by
      rw [← sin_pi_sub v,← sin_pi_sub t]
      exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith [ht.2])
    have hk' : 14*π-k*t ≤ π/2 := by
      linarith [mul_le_mul hk.1 h2 pi_pos.le hk0]
    have hy := sin_le_sin_of_le_of_le_pi_div_two
      (show -(π/2) ≤ 14*π-k*v by linarith [hv.2]) hk'
      (by linarith [mul_le_mul_of_nonneg_left ht.2 hk0])
    rw [reflect,reflect] at hy
    linarith [mul_le_mul_of_nonneg_left hs hr0]

#print axioms arc
end PrimeOrb.ConeArc31

