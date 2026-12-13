import OddIntegerGeometry

/-!
# The second-order remainder for the two conjugate powers

The line segments used in the two mean-value bounds lie in the
intersection of a closed ball and a right half-plane.
-/
namespace SuperZeta.RelativeSeries
open Set
noncomputable section

def linearPower (s w : ℂ) := -s * w ^ (-s-1)
def squarePower (s w : ℂ) := -s * ((-s-1) * w ^ (-s-1-1))

theorem taylor_power {s z c : ℂ} {A D M : ℝ}
    (hA : 0 < A) (hc : A ≤ c.re) (hz : A ≤ z.re) (hD : ‖z-c‖ ≤ D) (hM : 0 ≤ M)
    (bound : ∀ w : ℂ, A ≤ w.re → ‖squarePower s w‖ ≤ M) :
    ‖z^(-s) - c^(-s) - linearPower s c * (z-c)‖ ≤ M * D^2 := by
  let U := {w : ℂ | A ≤ w.re} ∩ Metric.closedBall c D
  have hD' : 0 ≤ D := (norm_nonneg _).trans hD
  have hC : Convex ℝ U :=
    (convex_halfSpace_ge Complex.reLm.isLinear A).inter (convex_closedBall _ _)
  have hc' : c ∈ U := ⟨hc,Metric.mem_closedBall_self hD'⟩
  have hz' : z ∈ U := ⟨hz,Metric.mem_closedBall.mpr (by rwa [dist_eq_norm])⟩
  have h₁ : ∀ w ∈ U, HasDerivWithinAt (linearPower s) (squarePower s w) U w := by
    intro w hw
    have ht : 0 < w.re := hA.trans_le hw.1
    exact ((Complex.hasStrictDerivAt_cpow_const (c:=-s-1)
      (Or.inl ht)).hasDerivAt.const_mul (-s)).hasDerivWithinAt
  have h₂ : ∀ w ∈ U, ‖linearPower s w-linearPower s c‖ ≤ M*D := by
    intro w hw
    have h := hC.norm_image_sub_le_of_norm_hasDerivWithin_le h₁
      (fun u hu => bound u hu.1) hc' hw
    exact h.trans (mul_le_mul_of_nonneg_left
      (by rw [← dist_eq_norm]; exact hw.2) hM)
  let f (w : ℂ) := w ^ (-s) - linearPower s c * w
  have h₃ : ∀ w ∈ U, HasDerivWithinAt f (linearPower s w - linearPower s c) U w := by
    intro w hw
    have ht : 0 < w.re := hA.trans_le hw.1
    have h := (Complex.hasStrictDerivAt_cpow_const (c:=-s) (Or.inl ht)).hasDerivAt.sub
      ((hasDerivAt_id' w).const_mul (linearPower s c))
    rw [mul_one] at h
    exact h.hasDerivWithinAt
  have h := hC.norm_image_sub_le_of_norm_hasDerivWithin_le h₃ h₂ hc' hz'
  rw [show z^(-s) - c^(-s) - linearPower s c * (z-c) = f z - f c by dsimp [f]; ring,
    pow_two]
  exact h.trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hD (by positivity))

theorem power_growth {w s : ℂ} {A a B : ℝ} (hA : 1 ≤ A) (hw : A ≤ w.re)
    (hs : s.re ≤ a) (ha : a ≤ 0) (hb : |s.im| ≤ B) :
    ‖w^s‖ ≤ A^a * Real.exp (Real.pi*B) := by
  have hnorm := hw.trans (Complex.re_le_norm w)
  apply (Complex.norm_cpow_le _ _).trans
  rw [div_eq_mul_inv,← Real.exp_neg]
  refine mul_le_mul ?_ (Real.exp_le_exp.mpr ?_) (by positivity) (by positivity)
  · exact (Real.rpow_le_rpow_of_exponent_le (hA.trans hnorm) hs).trans
      (Real.rpow_le_rpow_of_nonpos (by linarith) hnorm ha)
  · apply (neg_le_abs _).trans
    rw [abs_mul]
    exact mul_le_mul (Complex.abs_arg_le_pi _) hb (abs_nonneg _) Real.pi_pos.le

end
end SuperZeta.RelativeSeries
#print axioms SuperZeta.RelativeSeries.taylor_power
#print axioms SuperZeta.RelativeSeries.power_growth
