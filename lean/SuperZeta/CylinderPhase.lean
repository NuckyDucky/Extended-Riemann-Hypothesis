import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! The same relative phase is used on the spire and number-field pins. -/
namespace SuperZeta.CylinderPhase
noncomputable section
open Complex Set
open scoped ComplexConjugate

/-- A height increment in s, at log radius v. The ordinary input is w = 2s. -/
def turn (v h : ℝ) : ℂ := Complex.exp ((↑(-2 * h * v) : ℂ) * I)

theorem turn_unit (v h : ℝ) : ‖turn v h‖ = 1 := by
  simp [turn, Complex.norm_exp, Complex.mul_re]

theorem turn_add (v T h : ℝ) : turn v (T+h) = turn v T * turn v h := by
  rw [turn, turn, turn, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem turn_conj (v h : ℝ) : conj (turn v h) = turn v (-h) := by
  simp only [turn, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  ring

theorem relative_turn (v a h : ℝ) : turn v h * conj (turn a h) = turn (v-a) h := by
  rw [turn_conj, turn, turn, turn, ← Complex.exp_add]
  congr 1
  push_cast
  ring

def projection (a h v : ℝ) : ℝ := Real.cos (2*h*(v-a))

theorem relative_turn_re (v a h : ℝ) :
    (turn v h * conj (turn a h)).re = projection a h v := by
  rw [relative_turn]
  simp [turn, projection, Complex.exp_re, Complex.mul_re, Complex.mul_im]

/-- A nonzero spacing chosen before looking at the prime weights. -/
def spacing (a l r : ℝ) : ℝ := Real.pi / (6*(1+|l-a|+|r-l|))

theorem spacing_pos (a l r : ℝ) : 0 < spacing a l r := by
  unfold spacing
  positivity

theorem projection_bounds (a l r : ℝ) {v : ℝ} (hv : v ∈ Icc l r) :
    1/2 ≤ projection a (spacing a l r) v ∧ projection a (spacing a l r) v ≤ 1 := by
  let d := 1+|l-a|+|r-l|
  have hd : 0 < d := by dsimp [d]; positivity
  have h0 : l ≤ v := hv.1
  have h1 : v ≤ r := hv.2
  have habs : |v-a| ≤ d := by
    calc |v-a| = |(v-l)+(l-a)| := by ring_nf
         _ ≤ |v-l|+|l-a| := abs_add_le ..
         _ ≤ d := by dsimp [d]; rw [abs_of_nonneg (sub_nonneg.mpr h0),
                                      abs_of_nonneg (sub_nonneg.mpr (h0.trans h1))]; linarith
  have eqn : 2*spacing a l r*(v-a) = (Real.pi/3)*((v-a)/d) := by
    change 2*(Real.pi/(6*d))*(v-a) = _
    field_simp
    ring
  have hsmall : |(v-a)/d| ≤ 1 := by
    rw [abs_div, abs_of_pos hd, div_le_one hd]
    exact habs
  unfold projection
  rw [eqn]
  refine ⟨?_, Real.cos_le_one _⟩
  rw [← Real.cos_pi_div_three, ← Real.cos_abs ((Real.pi/3)*((v-a)/d))]
  apply Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos])
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ Real.pi/3)]
  simpa using mul_le_mul_of_nonneg_left hsmall (by positivity : 0 ≤ Real.pi/3)

end
end SuperZeta.CylinderPhase
