import DottieWords

/-! Exact gain in both directions perpendicular to the complex slice. -/
noncomputable section
namespace FieldTarget.Spire
open Real SuperZeta.Dottie Filter Topology

def lower (y : ℝ) (p : H) := put (-(Complex.I * y)) * p
def upper (y : ℝ) (p : H) := put (Complex.I * y) * NormedSpace.exp (lower y p)
def factor (y : ℝ) (p : H) := y^2 * gain (upper y p) * gain (lower y p)

theorem exact_factor (y : ℝ) (p : H) :
    normal (run (Complex.I * y) [false,true] p) = (factor y p : ℂ) * normal p := by
  change normal (NormedSpace.exp (upper y p)) = _
  rw [factor,normal_exp,upper,normal_left,normal_exp,lower,normal_left]
  push_cast
  ring_nf
  simp [Complex.I_sq]

private theorem smooth_gain {x : H} (hx : ‖x.im‖ ≠ 0) : ContinuousAt gain x := by
  unfold gain
  exact (Real.continuous_exp.comp Quaternion.continuous_re).continuousAt.mul
    ((Real.continuous_sin.comp Quaternion.continuous_im.norm).continuousAt.div
      Quaternion.continuous_im.norm.continuousAt hx)

private theorem logs {u : ℝ} (hc : Real.cos u ≠ 0) :
    lower (height u) (put (phasePair u).1) = put (lowerLog u) ∧
    upper (height u) (put (phasePair u).1) = put (upperLog u) := by
  have hl : lower (height u) (put (phasePair u).1) = put (lowerLog u) := by
    rw [lower,← map_mul]
    exact congrArg put (centerline_lifts hc).2
  refine ⟨hl,?_⟩
  rw [upper,hl,← exp_put,← map_mul]
  exact congrArg put (centerline_lifts hc).1

private theorem sizes {u : ℝ} (hu : 0 < u) :
    ‖(put (lowerLog u)).im‖ = u ∧ ‖(put (upperLog u)).im‖ = u := by
  have aux (x : H) (h : Quaternion.normSq x.im = u^2) : ‖x.im‖ = u := by
    rw [Quaternion.normSq_eq_norm_mul_self] at h
    nlinarith [norm_nonneg x.im]
  constructor <;> apply aux <;> simp [put,lowerLog,upperLog,Quaternion.normSq_def']

theorem factor_value {u : ℝ} (hu : 0 < u) (hc : Real.cos u ≠ 0) :
    factor (height u) (put (phasePair u).1) = Real.tan u ^ 2 := by
  obtain ⟨hl,hh⟩ := logs hc
  obtain ⟨hs,ht⟩ := sizes hu
  rw [factor,hl,hh,gain,gain,hs,ht]
  simp only [height,eccentricity,Real.exp_neg,Real.tan_eq_sin_div_cos]
  simp [put,lowerLog,upperLog]
  field_simp

/-- As the state approaches a planar fixed point from any off-plane direction,
the quotient of the two transverse vectors tends to a real scalar. -/
theorem gain_limit {u : ℝ} (hu : 0 < u) (hc : Real.cos u ≠ 0) :
    Tendsto (fun p => normal (run (Complex.I * height u) [false,true] p) / normal p)
      (𝓝[{p : H | normal p ≠ 0}] (put (phasePair u).1)) (𝓝 ((Real.tan u ^ 2 : ℝ) : ℂ)) := by
  let +nondep : NormedAlgebra ℚ H := .restrictScalars ℚ ℝ H
  have cl : Continuous (lower (height u)) := continuous_const.mul continuous_id
  have ch : Continuous (upper (height u)) := continuous_const.mul
    (NormedSpace.exp_continuous.comp cl)
  obtain ⟨hl,hh⟩ := logs hc
  obtain ⟨hs,ht⟩ := sizes hu
  have h : ContinuousAt (factor (height u)) (put (phasePair u).1) :=
    (continuousAt_const.mul ((smooth_gain (by rw [hh,ht];exact hu.ne')).comp ch.continuousAt)).mul
      ((smooth_gain (by rw [hl,hs];exact hu.ne')).comp cl.continuousAt)
  rw [← factor_value hu hc]
  apply ((Complex.continuous_ofReal.continuousAt.comp h).continuousWithinAt (s := {p : H | normal p ≠ 0})).tendsto.congr'
  filter_upwards [self_mem_nhdsWithin] with p hp
  rw [exact_factor,mul_div_cancel_right₀ _ (show normal p ≠ 0 from hp)]
  rfl

theorem transverse_below_one {d : ℝ} (hd : d ∈ Set.Ioo 0 (π/2)) (he : d = cos d) :
    factor (height d) (put (phasePair d).1) < 1 := by
  have hc : 0 < cos d := hd.1.trans_eq he
  have h := before_quarter hd he
  have ha := Real.cos_lt_cos_of_nonneg_of_le_pi_div_two hd.1.le
    (show π/4 ≤ π/2 by linarith [pi_pos]) h
  have hb := Real.sin_lt_sin_of_lt_of_le_pi_div_two
    (show -(π/2) ≤ d by linarith [pi_pos,hd.1]) (by linarith [pi_pos]) h
  rw [Real.cos_pi_div_four] at ha
  rw [Real.sin_pi_div_four] at hb
  have hs := Real.sin_pos_of_pos_of_lt_pi hd.1 (by linarith [hd.2,pi_pos])
  rw [factor_value hd.1 hc.ne',Real.tan_eq_sin_div_cos,div_pow,div_lt_iff₀ (by positivity)]
  nlinarith [sq_lt_sq' (by linarith : -cos d < sin d) (hb.trans ha)]

theorem transverse_at_quarter :
    factor (height (π/4)) (put (phasePair (π/4)).1) = 1 := by
  rw [factor_value (by positivity) (by rw [Real.cos_pi_div_four]; positivity),
    Real.tan_pi_div_four,one_pow]

end FieldTarget.Spire
end

#print axioms FieldTarget.Spire.exact_factor
#print axioms FieldTarget.Spire.factor_value
#print axioms FieldTarget.Spire.gain_limit
#print axioms FieldTarget.Spire.transverse_below_one
#print axioms FieldTarget.Spire.transverse_at_quarter
