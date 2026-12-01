import Discriminant23ThetaPaintChart

/-! Complex determinant weights on the three painted theta readings.
In Liu, §17.2, p. 139, the scalar on a summand with representative r
is l(det r). The result below is for finite supports at one address and
a common mixing matrix. It does not assume that the two section sums match. -/

namespace SuperZetaResearch.LiuComparison

open FieldTarget Matrix
open scoped ComplexConjugate

noncomputable section

theorem packPaint_complex_left (c a b : ℂ) :
    packPaint c 0 * packPaint a b = packPaint (c * a) (c * b) := by
  apply Quaternion.ext
  all_goals
    first | rw [Quaternion.re_mul] | rw [Quaternion.imI_mul] |
      rw [Quaternion.imJ_mul] | rw [Quaternion.imK_mul]
    simp [packPaint, Complex.mul_re, Complex.mul_im]

theorem packPaint_complex_right (c a b : ℂ) :
    packPaint a b * packPaint c 0 = packPaint (c * a) (conj c * b) := by
  apply Quaternion.ext
  all_goals
    first | rw [Quaternion.re_mul] | rw [Quaternion.imI_mul] |
      rw [Quaternion.imJ_mul] | rw [Quaternion.imK_mul]
    simp [packPaint, Complex.mul_re, Complex.mul_im]
  all_goals ring

theorem paint_scalar_orders_agree_iff (c a b : ℂ) :
    packPaint c 0 * packPaint a b = packPaint a b * packPaint c 0 ↔
      c = conj c ∨ b = 0 := by
  rw [packPaint_complex_left, packPaint_complex_right]
  constructor
  · intro h
    have hh := congrArg (fun q ↦ (readPaint q).2) h
    simp only [readPaint_pack] at hh
    exact (mul_eq_zero.mp (show (c - conj c) * b = 0 by rw [sub_mul, hh, sub_self])).imp_left
      sub_eq_zero.mp
  · rintro (hc | rfl)
    · rw [← hc]
    · simp

private theorem packPaint_add (a b c d : ℂ) :
    packPaint (a + c) (b + d) = packPaint a b + packPaint c d := by
  apply Quaternion.ext <;> rfl

/-- Each representative carries the same complex scalar on all three labels. -/
def leftWeightPaint (c : ℂ) (p : ℂ × Quaternion ℝ) : ℂ × Quaternion ℝ :=
  (c * p.1, packPaint c 0 * p.2)

private def packPhases (z : Fin 3 → ℂ) : ℂ × Quaternion ℝ :=
  (z 0, packPaint (z 1) (z 2))

private theorem packPhases_sum {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    (z : ι → Fin 3 → ℂ) :
    packPhases (∑ r ∈ s, c r • z r) = ∑ r ∈ s, leftWeightPaint (c r) (packPhases (z r)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [packPhases, packPaint]
    rfl
  | @insert r s hr ih =>
    rw [Finset.sum_insert hr, Finset.sum_insert hr, ← ih]
    apply Prod.ext
    · rfl
    · change packPaint (_ + _) (_ + _) = packPaint (c r) 0 * packPaint _ _ + packPaint _ _
      rw [packPaint_complex_left, packPaint_add]
      rfl

theorem weighted_paint_at_chart {Input Address ι : Type*} (chart : Input ≃ Address)
    (ω : ℂ) (u v : Input → ℂ) (s : Finset ι) (c : ι → ℂ)
    (z : ι → Input → Fin 3 → ℂ) (x : Input) :
    paintedCubicThetaReadings chart ω u v (fun y ↦ ∑ r ∈ s, c r • z r y) (chart x) =
      ∑ r ∈ s, leftWeightPaint (c r) (paintedCubicThetaReadings chart ω u v (z r) (chart x)) := by
  let M := cubicThetaMix (1 / 3) ω (u x) (v x)
  let F := cubicThetaFourier ω
  simp only [paintedCubicThetaReadings, Equiv.symm_apply_apply]
  change packPhases (F.mulVec (M.mulVec (∑ r ∈ s, c r • z r x))) =
    ∑ r ∈ s, leftWeightPaint (c r) (packPhases (F.mulVec (M.mulVec (z r x))))
  rw [Matrix.mulVec_sum, Matrix.mulVec_sum]
  simp_rw [Matrix.mulVec_smul]
  exact packPhases_sum _ _ _

/-- Decode after the entire finite weighted section sum at the original point. -/
theorem decode_weighted_paint_at_chart {Input Address ι : Type*} (chart : Input ≃ Address)
    {ω : ℂ} (hω : ω ^ 2 + ω + 1 = 0) (u v : Input → ℂ) (s : Finset ι) (c : ι → ℂ)
    (z : ι → Input → Fin 3 → ℂ) (x : Input) (huv : u x * v x = 1) :
    chart.symm (chart x) = x ∧
      decodeCubicThetaReadings ω (u x) (v x)
        (∑ r ∈ s, leftWeightPaint (c r) (paintedCubicThetaReadings chart ω u v (z r) (chart x))) =
        ∑ r ∈ s, c r • z r x := by
  rw [← weighted_paint_at_chart]
  exact painted_cubic_theta_recovers_at_chart chart hω u v _ x huv

/-- The two finite supports can be different. For Liu (69), cX and cY are
the determinant weights on the covector and column representatives; the
common multiplier on the column side is l(det k). -/
theorem painted_section_matching_iff {Input Address ι κ : Type*} (chart : Input ≃ Address)
    {ω : ℂ} (hω : ω ^ 2 + ω + 1 = 0) (u v : Input → ℂ) (x : Input)
    (huv : u x * v x = 1) (sX : Finset ι) (sY : Finset κ) (cX : ι → ℂ) (cY : κ → ℂ)
    (zX : ι → Input → Fin 3 → ℂ) (zY : κ → Input → Fin 3 → ℂ) (multiplier : ℂ) :
    (∑ r ∈ sX, leftWeightPaint (cX r) (paintedCubicThetaReadings chart ω u v (zX r) (chart x))) =
      (∑ r ∈ sY, leftWeightPaint (multiplier * cY r)
        (paintedCubicThetaReadings chart ω u v (zY r) (chart x))) ↔
    (∑ r ∈ sX, cX r • zX r x) = multiplier • ∑ r ∈ sY, cY r • zY r x := by
  rw [Finset.smul_sum]
  simp_rw [smul_smul]
  constructor
  · intro h
    have hh := congrArg (decodeCubicThetaReadings ω (u x) (v x)) h
    simpa only [(decode_weighted_paint_at_chart chart hω u v sX cX zX x huv).2,
      (decode_weighted_paint_at_chart chart hω u v sY (fun r ↦ multiplier * cY r) zY x huv).2]
      using hh
  · intro h
    rw [← weighted_paint_at_chart, ← weighted_paint_at_chart]
    simp only [paintedCubicThetaReadings, Equiv.symm_apply_apply, h]

#print axioms packPaint_complex_left
#print axioms packPaint_complex_right
#print axioms paint_scalar_orders_agree_iff
#print axioms weighted_paint_at_chart
#print axioms decode_weighted_paint_at_chart
#print axioms painted_section_matching_iff

end
end SuperZetaResearch.LiuComparison
