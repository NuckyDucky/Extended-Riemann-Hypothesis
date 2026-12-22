import GreenWavePaint
import MemeTriad

/-! A signed wave has a pure quaternion reading. Its square forgets the
orientation, which can be retained separately in the same marked word. -/
noncomputable section
namespace GreenFoldPaint
open FieldTarget.CylinderThesis.Triad (s ss s_pos)
open GreenWavePaint

def q (x : ℝ) : Quaternion ℝ := ⟨0, 0, -|x|/2, s*x/2⟩

theorem normSq_q (x : ℝ) : Quaternion.normSq (q x) = x^2 := by
  rw [Quaternion.normSq_def']
  simp only [q]
  linear_combination (1/4)*sq_abs x + (x^2/4)*ss

theorem square (x : ℝ) : q x ^ 2 = -(↑(x^2) : Quaternion ℝ) := by
  rw [← normSq_q x]
  exact Quaternion.sq_eq_neg_normSq.mpr rfl

theorem magnitude (x : ℝ) : Real.sqrt (Quaternion.normSq (q x)) = |x| := by
  rw [normSq_q, Real.sqrt_sq_eq_abs]

theorem read_j (x : ℝ) : -2 * (q x).imJ = |x| := by
  change -2 * (-|x|/2) = _
  ring

theorem read_k (x : ℝ) : 2 * (q x).imK / s = x := by
  change 2 * (s*x/2) / s = _
  rw [div_eq_iff s_pos.ne']
  ring

theorem square_neg (x : ℝ) : q (-x)^2 = q x^2 := by
  rw [square, square, neg_sq]

theorem ambiguity : q 1 ≠ q (-1) ∧ q 1 ^ 2 = q (-1) ^ 2 := by
  refine ⟨fun h => ?_, (square_neg 1).symm⟩
  have h₁ := read_k 1
  rw [h, read_k] at h₁
  norm_num at h₁

theorem sqrt_lipschitz (p r : Quaternion ℝ) :
    |Real.sqrt (Quaternion.normSq p) - Real.sqrt (Quaternion.normSq r)| ≤
      Real.sqrt (Quaternion.normSq (p-r)) := by
  have h (z : Quaternion ℝ) : Real.sqrt (Quaternion.normSq z) = ‖z‖ := by
    rw [Quaternion.normSq_eq_norm_mul_self, ← sq, Real.sqrt_sq (norm_nonneg _)]
  rw [h,h,h]
  exact abs_norm_sub_norm_le p r

variable {I : Type} [Fintype I] [DecidableEq I]

def saved (r : Rule ℝ I ℕ) (i : I) : Quaternion ℝ :=
  r.read (fun x n => q x ^ n) i

theorem read_pair (r : Rule ℝ I ℕ) (i j : I) (hi : i ∈ r.tags) (hj : j ∈ r.tags)
    (ei : r.exponent i = 1) (ej : r.exponent j = 2) (same : r.source i = r.source j) :
    i ≠ j ∧ saved r i = q (r.source i) ∧
    saved r j = -(↑((r.source i)^2) : Quaternion ℝ) ∧
    2 * (saved r i).imK / s = r.source i ∧
    Real.sqrt (-(saved r j).re) = |r.source i| := by
  have ne : i ≠ j := by
    intro e
    rw [e, ej] at ei
    contradiction
  rw [saved, saved, r.read_eq _ i hi, r.read_eq _ j hj, ei, ej, pow_one, ← same, square]
  refine ⟨ne, rfl, rfl, read_k _, ?_⟩
  change Real.sqrt (- -((r.source i)^2)) = _
  rw [neg_neg, Real.sqrt_sq_eq_abs]

#print axioms normSq_q
#print axioms square
#print axioms magnitude
#print axioms read_j
#print axioms read_k
#print axioms square_neg
#print axioms ambiguity
#print axioms sqrt_lipschitz
#print axioms read_pair
end GreenFoldPaint
