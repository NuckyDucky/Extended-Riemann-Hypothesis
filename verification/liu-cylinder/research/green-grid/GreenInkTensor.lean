import PaintBlock
import Mathlib.LinearAlgebra.Matrix.Trace

/-! Real coordinate tensors of the existing quaternion ink.
Coordinates are ordered as the real part followed by i, j, k. -/
noncomputable section
namespace GreenInkTensor
open FieldTarget.Spire.Block (ink)
open FieldTarget.CylinderThesis.Triad (s ss)

abbrev Tensor := Matrix (Fin 4) (Fin 4) ℝ

def coords (q : Quaternion ℝ) : Fin 4 → ℝ := ![q.re, q.imI, q.imJ, q.imK]

def outer (q r : Quaternion ℝ) : Tensor :=
  Matrix.of fun i j => coords q i * coords r j

def kk (M : Tensor) : ℝ := M 3 3
def lorentz (M : Tensor) : ℝ := M 2 2 - kk M / 3
def wedge (M : Tensor) : ℝ := M 2 3 - M 3 2

theorem trace_outer (q r : Quaternion ℝ) :
    (outer q r).trace = (q * star r).re := by
  simp [Matrix.trace, Fin.sum_univ_succ, outer, coords]
  ring

theorem kk_ink (E V D F W C : ℝ) :
    kk (outer (ink E V D) (ink F W C)) = 3 * D * C := by
  change s * D * (s * C) = _
  linear_combination (D*C)*ss

theorem trace_ink (E V D F W C : ℝ) :
    (outer (ink E V D) (ink F W C)).trace = E*F + V*W + 3*D*C := by
  rw [trace_outer]
  simp [ink]
  linear_combination (D*C)*ss

theorem lorentz_ink (E V D F W C : ℝ) :
    lorentz (outer (ink E V D) (ink F W C)) = V*W - D*C := by
  rw [lorentz, kk_ink]
  change (-V)*(-W) - 3*D*C/3 = _
  ring

theorem lorentz_diag (E P N : ℝ) :
    lorentz (outer (ink E (P+N) (P-N)) (ink E (P+N) (P-N))) = 4*P*N := by
  rw [lorentz_ink]
  ring

theorem wedge_ink (E V D F W C : ℝ) :
    wedge (outer (ink E V D) (ink F W C)) = s * (D*W - V*C) := by
  change (-V)*(s*C) - (s*D)*(-W) = _
  ring

theorem wedge_masses (E P N F Q M : ℝ) :
    wedge (outer (ink E (P+N) (P-N)) (ink F (Q+M) (Q-M))) =
      2*s*(P*M - N*Q) := by
  rw [wedge_ink]
  ring

#print axioms trace_outer
#print axioms kk_ink
#print axioms trace_ink
#print axioms lorentz_ink
#print axioms lorentz_diag
#print axioms wedge_ink
#print axioms wedge_masses
end GreenInkTensor
