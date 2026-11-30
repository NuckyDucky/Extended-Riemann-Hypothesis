import Discriminant23ThetaPaint
import Discriminant23PaintedFrobenius

/-! At a reversible Super Zeta address, keep the constant reading and
store the two nonconstant Fourier phases in the existing quaternion. -/

namespace SuperZetaResearch.LiuComparison

open FieldTarget Matrix

noncomputable section

/-- Keep the constant reading alongside the two ordered quaternion slots. -/
def paintedCubicThetaReadings {Input Address : Type*} (chart : Input ≃ Address) (ω : ℂ)
    (u v : Input → ℂ) (readings : Input → Fin 3 → ℂ) (address : Address) : ℂ × Quaternion ℝ :=
  let x := chart.symm address
  let mixed := (cubicThetaMix (1 / 3) ω (u x) (v x)).mulVec (readings x)
  let phases := (cubicThetaFourier ω).mulVec mixed
  (phases 0, packPaint (phases 1) (phases 2))

def decodeCubicThetaReadings (ω u v : ℂ) (paint : ℂ × Quaternion ℝ) : Fin 3 → ℂ :=
  let phases := readPaint paint.2
  let mixed := ((1 / 3 : ℂ) • cubicThetaFourier (ω ^ 2)).mulVec
    ![paint.1, phases.1, phases.2]
  (cubicThetaMix (1 / 3) ω v u).mulVec mixed

theorem painted_cubic_theta_recovers_at_chart {Input Address : Type*} (chart : Input ≃ Address)
    {ω : ℂ} (hω : ω ^ 2 + ω + 1 = 0) (u v : Input → ℂ)
    (readings : Input → Fin 3 → ℂ) (x : Input) (huv : u x * v x = 1) :
    chart.symm (chart x) = x ∧
      decodeCubicThetaReadings ω (u x) (v x)
        (paintedCubicThetaReadings chart ω u v readings (chart x)) = readings x := by
  refine ⟨chart.symm_apply_apply x, ?_⟩
  let mixed := (cubicThetaMix (1 / 3) ω (u x) (v x)).mulVec (readings x)
  let phases := (cubicThetaFourier ω).mulVec mixed
  simp only [paintedCubicThetaReadings, Equiv.symm_apply_apply, decodeCubicThetaReadings,
    readPaint_pack]
  change (cubicThetaMix (1 / 3) ω (v x) (u x)).mulVec
    (((1 / 3 : ℂ) • cubicThetaFourier (ω ^ 2)).mulVec ![phases 0, phases 1, phases 2]) = readings x
  have hTuple : ![phases 0, phases 1, phases 2] = phases := by
    funext i
    fin_cases i <;> rfl
  have hThird : (3 : ℂ) * (1 / 3) = 1 := by norm_num
  rw [hTuple]
  change (cubicThetaMix (1 / 3) ω (v x) (u x)).mulVec
    (((1 / 3 : ℂ) • cubicThetaFourier (ω ^ 2)).mulVec
      ((cubicThetaFourier ω).mulVec mixed)) = readings x
  have hInverse : ((1 / 3 : ℂ) • cubicThetaFourier (ω ^ 2)).mulVec
      ((cubicThetaFourier ω).mulVec mixed) = mixed := by
    rw [mulVec_mulVec, (cubic_fourier_inverse hω hThird).1, one_mulVec]
  rw [hInverse]
  exact cubic_theta_recovers_labels hω hThird huv (readings x)

#print axioms painted_cubic_theta_recovers_at_chart

end

end SuperZetaResearch.LiuComparison
