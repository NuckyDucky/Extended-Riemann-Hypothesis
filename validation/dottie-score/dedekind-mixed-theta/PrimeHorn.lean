import Mathlib.Algebra.Quaternion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The geometry and signed volume of the prime horn. The rail is the `i` axis. -/

open scoped BigOperators Quaternion

namespace PrimeHorn

noncomputable section

def paint (rotor corner : ℍ[ℝ]) : ℍ[ℝ] := rotor * corner * star rotor

def radialSq (q : ℍ[ℝ]) : ℝ := q.imJ ^ 2 + q.imK ^ 2

theorem paint_radius_axial (rotor corner : ℍ[ℝ])
    (hrotor : Quaternion.normSq rotor = 1) (hpure : corner.re = 0)
    (hcorner : Quaternion.normSq corner = 1) :
    radialSq (paint rotor corner) + (paint rotor corner).imI ^ 2 = 1 := by
  have real_comm (u v : ℍ[ℝ]) : (u * v).re = (v * u).re := by
    simp only [Quaternion.re_mul]
    ring
  have hre : (paint rotor corner).re = 0 := by
    unfold paint
    rw [real_comm (rotor * corner) (star rotor), ← mul_assoc,
      Quaternion.star_mul_self, hrotor]
    simpa using hpure
  have hnorm : Quaternion.normSq (paint rotor corner) = 1 := by
    simp [paint, map_mul, hrotor, hcorner]
  rw [Quaternion.normSq_def', hre] at hnorm
  unfold radialSq
  nlinarith only [hnorm]

def swapRotor (angle : ℝ) : ℍ[ℝ] :=
  ⟨Real.cos (angle / 2), 0, Real.sin (angle / 2), 0⟩

theorem swapRotor_normSq (angle : ℝ) : Quaternion.normSq (swapRotor angle) = 1 := by
  rw [Quaternion.normSq_def']
  simp [swapRotor, add_comm]

theorem swap_axial (angle : ℝ) (corner : ℍ[ℝ]) (htransverse : corner.imI = 0) :
    (paint (swapRotor angle) corner).imI = corner.imK * Real.sin angle := by
  have hsin : Real.sin angle = 2 * Real.sin (angle / 2) * Real.cos (angle / 2) := by
    convert Real.sin_two_mul (angle / 2) using 1
    congr 1
    ring
  rw [hsin]
  simp [paint, swapRotor, htransverse]
  ring

theorem swap_radiusSq_of_off_axis (angle : ℝ) (corner : ℍ[ℝ])
    (hpure : corner.re = 0) (hunit : Quaternion.normSq corner = 1)
    (htransverse : corner.imI = 0) (hoff : corner.imK ^ 2 = 3 / 4) :
    radialSq (paint (swapRotor angle) corner) = (5 + 3 * Real.cos (2 * angle)) / 8 := by
  have hr := paint_radius_axial (swapRotor angle) corner (swapRotor_normSq angle) hpure hunit
  rw [swap_axial angle corner htransverse, mul_pow, hoff] at hr
  rw [Real.cos_two_mul_eq_one_sub]
  linarith only [hr]

/-- The signed axial Jacobian is `1 + scale * z'` for a corner at `x + scale * z x`. -/
def centerDensity (z : ℝ → ℝ) (x : ℝ) : ℝ := Real.pi * (1 - z x ^ 2)

def signedDensity (scale : ℝ) (z z' : ℝ → ℝ) (x : ℝ) : ℝ :=
  centerDensity z x * (1 + scale * z' x)

def correction (scale z : ℝ) : ℝ := Real.pi * scale * (z - z ^ 3 / 3)

theorem signed_cell_sub_center (scale a b : ℝ) (z z' : ℝ → ℝ)
    (hderiv : ∀ x, HasDerivAt z (z' x) x) (hcontinuous : Continuous z') :
    (∫ x in a..b, signedDensity scale z z' x) - (∫ x in a..b, centerDensity z x) =
      correction scale (z b) - correction scale (z a) := by
  have hz : Continuous z := continuous_iff_continuousAt.mpr fun x => (hderiv x).continuousAt
  have hc : Continuous (centerDensity z) :=
    continuous_const.mul (continuous_const.sub (hz.pow 2))
  have hs : Continuous (signedDensity scale z z') :=
    hc.mul (continuous_const.add (continuous_const.mul hcontinuous))
  rw [← intervalIntegral.integral_sub (hs.intervalIntegrable a b) (hc.intervalIntegrable a b)]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x => correction scale (z x)) _ ((hs.sub hc).intervalIntegrable a b)
  intro x _
  have h := ((hderiv x).sub (((hderiv x).pow 3).div_const 3)).const_mul (Real.pi * scale)
  convert h using 1 <;> try dsimp [signedDensity, centerDensity, correction] <;> ring

private theorem sum_endpoint_differences (n : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ Finset.range n, (f (i + 1) - f i)) = f n - f 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

/-- Different analytic formulas can be used on adjoining cells. Only their lead values
must agree at the knots. This allows a change of angular speed at prime-window events. -/
theorem signed_horn_eq_center_at_zero_endpoints (n : ℕ) (scale : ℝ)
    (knots leads : ℕ → ℝ) (z z' : ℕ → ℝ → ℝ)
    (hderiv : ∀ i < n, ∀ x, HasDerivAt (z i) (z' i x) x)
    (hcontinuous : ∀ i < n, Continuous (z' i))
    (hleft : ∀ i < n, z i (knots i) = leads i)
    (hright : ∀ i < n, z i (knots (i + 1)) = leads (i + 1))
    (hfirst : leads 0 = 0) (hlast : leads n = 0) :
    (∑ i ∈ Finset.range n, ∫ x in knots i..knots (i + 1), signedDensity scale (z i) (z' i) x) =
      ∑ i ∈ Finset.range n, ∫ x in knots i..knots (i + 1), centerDensity (z i) x := by
  apply sub_eq_zero.mp
  rw [← Finset.sum_sub_distrib]
  calc
    _ = ∑ i ∈ Finset.range n, (correction scale (leads (i + 1)) - correction scale (leads i)) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hin := Finset.mem_range.mp hi
      rw [signed_cell_sub_center scale _ _ _ _ (hderiv i hin) (hcontinuous i hin),
        hleft i hin, hright i hin]
    _ = 0 := by
      simpa only [hfirst, hlast, sub_self] using
        (sum_endpoint_differences n (fun i => correction scale (leads i)))

def angleAt (anchor phase slope x : ℝ) : ℝ := phase + slope * (x - anchor)

private def swapPrimitive (anchor phase slope x : ℝ) : ℝ :=
  Real.pi * (5 / 8 * x + 3 / 8 * (Real.sin (2 * angleAt anchor phase slope x) / (2 * slope)))

/-- Exact contribution of one affine-angle cell of an off-axis swap. -/
theorem off_axis_swap_cell_volume (a b phase slope : ℝ) (hslope : slope ≠ 0) :
    (∫ x in a..b, Real.pi * ((5 + 3 * Real.cos (2 * angleAt a phase slope x)) / 8)) =
    Real.pi * (5 * (b - a) / 8 +
      3 / 8 * ((Real.sin (2 * (phase + slope * (b - a))) - Real.sin (2 * phase)) / (2 * slope))) := by
  have hangle (x : ℝ) : HasDerivAt (angleAt a phase slope) slope x := by
    change HasDerivAt (fun y => phase + slope * (y - a)) slope x
    convert (((hasDerivAt_id x).sub_const a).const_mul slope).const_add phase using 1 <;> simp
  have hderive (x : ℝ) : HasDerivAt (swapPrimitive a phase slope)
      (Real.pi * ((5 + 3 * Real.cos (2 * angleAt a phase slope x)) / 8)) x := by
    have hsin := (Real.hasDerivAt_sin (2 * angleAt a phase slope x)).comp x ((hangle x).const_mul 2)
    have h := (((hasDerivAt_id x).const_mul (5 / 8 : ℝ)).add
      ((hsin.div_const (2 * slope)).const_mul (3 / 8 : ℝ))).const_mul Real.pi
    convert h using 1
    · rfl
    · field_simp
  have hcontinuous : Continuous (fun x : ℝ => Real.pi * ((5 + 3 * Real.cos
      (2 * angleAt a phase slope x)) / 8)) := by
    unfold angleAt
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderive x)
    (hcontinuous.intervalIntegrable a b)]
  simp only [swapPrimitive, angleAt, sub_self, mul_zero, add_zero]
  ring

theorem off_axis_full_swap_volume (a b : ℝ) (hab : a < b) :
    (∫ x in a..b, Real.pi * ((5 + 3 * Real.cos (2 * angleAt a 0 (Real.pi / (b - a)) x)) / 8)) =
      Real.pi * (5 * (b - a) / 8) := by
  have hlength : b - a ≠ 0 := sub_ne_zero.mpr (ne_of_gt hab)
  rw [off_axis_swap_cell_volume a b 0 _ (div_ne_zero Real.pi_ne_zero hlength),
    div_mul_cancel₀ Real.pi hlength]
  simp

theorem offset_window_rate_pos {score bound : ℝ} (hbound : |score| ≤ bound) :
    0 < 1 + bound + score := by
  linarith [neg_abs_le score]

/-- Dividing by the total positive mass preserves the angle at a prime boundary. -/
theorem normalized_event_angles_sum (n : ℕ) (mass : ℕ → ℝ) (angle : ℝ)
    (htotal : (∑ i ∈ Finset.range n, mass i) ≠ 0) :
    (∑ i ∈ Finset.range n, (angle / (∑ j ∈ Finset.range n, mass j)) * mass i) = angle := by
  rw [← Finset.mul_sum]
  exact div_mul_cancel₀ angle htotal

#print axioms paint_radius_axial
#print axioms swap_axial
#print axioms swap_radiusSq_of_off_axis
#print axioms signed_cell_sub_center
#print axioms signed_horn_eq_center_at_zero_endpoints
#print axioms off_axis_swap_cell_volume
#print axioms off_axis_full_swap_volume
#print axioms offset_window_rate_pos
#print axioms normalized_event_angles_sum

end

end PrimeHorn
