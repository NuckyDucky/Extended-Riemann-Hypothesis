import TentCellRow

/-!
Integral preservation and the extra mesh factor from cancelling
the constant part of any varying weight on a single cell.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.TurnPulse.Cell
open Real MeasureTheory

def line (a b y d t : ℝ) := y + d * (t - (a + b) / 2)

theorem mean_line (a b y d : ℝ) :
    (∫ t in a..b, line a b y d t) = (b - a) * y := by
  let g (t : ℝ) := y * t + d / 2 * (t - (a + b) / 2) ^ 2
  have hg (t : ℝ) : HasDerivAt g (line a b y d t) t := by
    have h := ((hasDerivAt_id' t).const_mul y).add
      ((((hasDerivAt_id' t).sub_const ((a+b)/2)).pow 2).const_mul (d/2))
    convert h using 1
    unfold line
    ring
  have hc : Continuous (line a b y d) := by unfold line; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hg t)
    (hc.intervalIntegrable a b)]
  unfold g
  ring

theorem adjacent (a b e y z : ℝ) (h : a < e) :
    ∃ d : ℝ, line a b y d ((a+b)/2) = y ∧ line a b y d ((b+e)/2) = z ∧
      (∫ t in a..b, line a b y d t) = (b-a)*y ∧
      (∫ t in b..e, line a b y d t) = (e-b)*z := by
  let d := 2 * (z-y) / (e-a)
  have hn : e-a ≠ 0 := (sub_pos.mpr h).ne'
  have ht (t : ℝ) : line a b y d t = line b e z d t := by
    unfold line d
    field_simp
    ring
  refine ⟨d, by simp [line], ?_, mean_line .., ?_⟩
  · rw [ht]
    simp [line]
  · simp_rw [ht]
    exact mean_line ..

theorem remove_constant {a b c : ℝ} {f k : ℝ → ℝ} (hf : Continuous f)
    (hk : Continuous k) (hi : (∫ t in a..b, f t) = 0) :
    (∫ t in a..b, k t * f t) = ∫ t in a..b, (k t - c) * f t := by
  simp_rw [sub_mul]
  rw [intervalIntegral.integral_sub (f := fun t => k t * f t) (g := fun t => c * f t)
    ((hk.mul hf).intervalIntegrable a b)
    ((continuous_const.mul hf).intervalIntegrable a b),
    intervalIntegral.integral_const_mul, hi, mul_zero, sub_zero]

theorem area_error {a b c y d K V : ℝ} {f k : ℝ → ℝ} (hab : a ≤ b)
    (hf : Continuous f) (hk : Continuous k) (hi : (∫ t in a..b, f t) = (b-a)*y)
    (hv : ∀ t ∈ Set.Icc a b, |f t - line a b y d t| ≤ (b-a)*V)
    (hl : ∀ t ∈ Set.Icc a b, |k t - c| ≤ (b-a)*K) :
    |∫ t in a..b, k t * (f t - line a b y d t)| ≤ (b-a)^3 * K * V := by
  have hc : Continuous (line a b y d) := by unfold line; fun_prop
  have hz : (∫ t in a..b, f t - line a b y d t) = 0 := by
    rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
      hi, mean_line, sub_self]
  rw [remove_constant (f := fun t => f t - line a b y d t) (c := c) (hf.sub hc) hk hz, ← Real.norm_eq_abs]
  have hu := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := a) (b := b) (C := ((b-a)*K)*((b-a)*V))
    (f := fun t => (k t - c) * (f t - line a b y d t)) (by
      intro t ht
      rw [Set.uIoc_of_le hab] at ht
      have he : t ∈ Set.Icc a b := ⟨ht.1.le, ht.2⟩
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hl t he) (hv t he) (abs_nonneg _) ((abs_nonneg _).trans (hl t he)))
  rw [abs_of_nonneg (sub_nonneg.mpr hab)] at hu
  exact hu.trans_eq (by ring)

#print axioms mean_line
#print axioms adjacent
#print axioms remove_constant
#print axioms area_error
end FieldTarget.CylinderThesis.TurnPulse.Cell
