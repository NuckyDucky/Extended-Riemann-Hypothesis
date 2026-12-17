import SquareArithmetic
import Mathlib.Analysis.Normed.Group.Tannery

/-! An unconditional end value for the rescaled arithmetic reading.
All squared-zero contributions disappear after multiplication by 2^m.
Only the explicitly known pole remains. -/
noncomputable section
namespace FieldTarget.NewtonReview.SquareTest
open Complex Filter Topology
open scoped ComplexConjugate

variable (K : Type) [Field K] [NumberField K]

theorem scaled_vanishes (N : ℕ) (p : ℕ → ℝ) :
    Tendsto (fun m : ℕ => 2^m * Q (9/4) (atTwo K) N p m) atTop (𝓝 0) := by
  let v := filtered K N p 0
  have hv : Summable (fun i => ‖v i‖) := (block_series K N p 0).summable.norm
  let f (m : ℕ) (i : Copies K) := (v i * (2*q K i)^m).re
  have small (i : Copies K) : ‖2*q K i‖ < 1 := by
    rw [norm_mul,Complex.norm_ofNat]
    change 2 * ‖node (9/4) i.1‖ < 1
    linarith only [below_half K (is_root K i)]
  have hs (m : ℕ) : HasSum (f m) (2^m * Q (9/4) (atTwo K) N p m) := by
    refine ((Q_series K N p m).mul_left (2^m)).congr_fun fun i => ?_
    dsimp only [f,v,filtered]
    rw [← Complex.re_ofReal_mul]
    push_cast
    congr 1
    ring
  have lim (i : Copies K) : Tendsto (fun m => f m i) atTop (𝓝 0) := by
    have h := Complex.continuous_re.continuousAt.tendsto.comp
      ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (small i)).const_mul (v i))
    simpa [Function.comp_def,f] using h
  have bound (m : ℕ) (i : Copies K) : ‖f m i‖ ≤ ‖v i‖ := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul,norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (small i).le)
  have h := tendsto_tsum_of_dominated_convergence (f:=f) hv lim (Eventually.of_forall bound)
  simpa only [HasSum.tsum_eq (hs _),tsum_zero] using h

theorem arithmetic_limit (N : ℕ) (p : ℕ → ℝ) :
    Tendsto (fun m : ℕ => 2^m * Q (9/4) (arithmetic K) N p m) atTop
      (𝓝 ((read N p (1/2)).re^2 / 16)) := by
  convert (scaled_vanishes K N p).add_const ((read N p (1/2)).re^2 / 16) using 1
  · funext m
    rw [adjustment,mul_add,← mul_div_assoc,← mul_assoc,← mul_pow]
    norm_num
  · rw [zero_add]

theorem arithmetic_late {N : ℕ} {p : ℕ → ℝ} (hp : read N p (1/2) ≠ 0) :
    ∀ᶠ m : ℕ in atTop, 0 < Q (9/4) (arithmetic K) N p m := by
  have he : conj (read N p (1/2)) = read N p (1/2) := by
    rw [← read_conj,show conj (1/2:ℂ) = 1/2 by rw [map_div₀,map_one,map_ofNat]]
  have hr : (read N p (1/2)).re ≠ 0 := by
    obtain ⟨r,hr⟩ := Complex.conj_eq_iff_real.mp he
    rw [hr,Complex.ofReal_re]
    exact fun h => hp (by rw [hr,h,ofReal_zero])
  filter_upwards [(arithmetic_limit K N p).eventually (lt_mem_nhds (by positivity :
    0 < (read N p (1/2)).re^2 / 16))] with m hm
  exact pos_of_mul_pos_right hm (by positivity)

end FieldTarget.NewtonReview.SquareTest
open FieldTarget.NewtonReview.SquareTest
#print axioms scaled_vanishes
#print axioms arithmetic_limit
#print axioms arithmetic_late
