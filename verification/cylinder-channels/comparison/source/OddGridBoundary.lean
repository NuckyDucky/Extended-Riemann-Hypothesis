import OddIntegerGeometry
import Mathlib.Analysis.PSeries

/-!
# The integer-grid boundary at −1/2

The principal square roots leave exactly twice the negative angular
displacement. Its size dominates a fixed multiple of the harmonic series.
-/
namespace SuperZeta.RelativeSeries
open UnitSpectrum RootBounds QuartetRadius Real Filter Finset
open scoped ComplexConjugate
noncomputable section

theorem grid_boundary_angle (n : ℕ) :
    (6/5) / (21*((n:ℝ)+1)) ≤ endpoint n - x (levelHeight n) := by
  let t := levelHeight n
  obtain ⟨ht,hl⟩ := levelHeight_spec n
  change 2*(θ t+x t)-π = _ at hl
  have hd : endpoint n - x t = θ t-π/2 := by unfold endpoint; linarith
  have hs : 0 < sinh t := sinh_pos_iff.mpr ht
  have ha : 0 < a t := div_pos ht hs
  have hb : a t < 1 := (div_lt_one hs).mpr (self_lt_sinh_iff.mpr ht)
  have hu : sinh t ≤ 21*((n:ℝ)+1) := by
    rw [sinh_eq]
    have he : exp t ≤ 21*((n:ℝ)+1) := (level_growth n).2
    linarith [exp_pos (-t), exp_pos t]
  calc
    _ ≤ t / sinh t := div_le_div₀ ht.le (height_lower n).le hs hu
    _ = sin (endpoint n - x t) := by
      rw [hd,sin_sub_pi_div_two,
        show cos (θ t) = -a t from cos_arccos (by linarith) (by linarith),neg_neg]
      rfl
    _ ≤ _ := Real.sin_le (angle_product n).1

theorem grid_boundary_pair (n : ℕ) :
    node n ^ (1/2:ℂ) + conj (node n) ^ (1/2:ℂ) - 2 * grid n ^ (1/2:ℂ) =
      ((-2 * (endpoint n - x (levelHeight n)) : ℝ) : ℂ) := by
  have hp : 0 < position n := by unfold position; positivity
  have hx : 0 < (u (levelHeight n)).re := hp.trans_le (level_coordinates n).2.1
  have hc : 0 < (conj (u (levelHeight n))).re := hx
  have he : 0 < endpoint n := by unfold endpoint; positivity
  rw [node,map_pow,grid,Complex.ofReal_pow,one_div,
    Complex.sq_cpow_two_inv hx,Complex.sq_cpow_two_inv hc,
    Complex.sq_cpow_two_inv (by exact he),Complex.add_conj]
  change ((2 * x (levelHeight n) : ℝ) : ℂ) - 2 * (endpoint n : ℂ) = _
  push_cast
  ring

theorem grid_boundary_atBot :
    Tendsto (fun N : ℕ => (∑ n ∈ range N,
      (node n ^ (1/2:ℂ) + conj (node n) ^ (1/2:ℂ) - 2 * grid n ^ (1/2:ℂ))).re)
      atTop atBot := by
  refine tendsto_atBot_mono ?_ (Real.tendsto_sum_range_one_div_nat_succ_atTop.const_mul_atTop_of_neg
    (show (-4/35:ℝ) < 0 by norm_num))
  intro N
  simp only [grid_boundary_pair, ← Complex.ofReal_sum, Complex.ofReal_re, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n _
  calc
    _ ≤ -2 * ((6/5) / (21*((n:ℝ)+1))) :=
      mul_le_mul_of_nonpos_left (grid_boundary_angle n) (by norm_num)
    _ = _ := by field_simp; ring

theorem grid_boundary_not_summable :
    ¬ Summable (fun n : ℕ =>
      node n ^ (1/2:ℂ) + conj (node n) ^ (1/2:ℂ) - 2 * grid n ^ (1/2:ℂ)) := by
  intro h
  exact not_tendsto_atBot_of_tendsto_nhds
    (Complex.continuous_re.continuousAt.tendsto.comp h.hasSum.tendsto_sum_nat)
    grid_boundary_atBot

end
end SuperZeta.RelativeSeries
#print axioms SuperZeta.RelativeSeries.grid_boundary_angle
#print axioms SuperZeta.RelativeSeries.grid_boundary_pair
#print axioms SuperZeta.RelativeSeries.grid_boundary_atBot
#print axioms SuperZeta.RelativeSeries.grid_boundary_not_summable
