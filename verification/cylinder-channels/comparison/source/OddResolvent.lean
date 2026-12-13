import OddConvergence
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.LogDerivUniformlyOn
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn

/-!
# The reciprocal powers of the entire squared-root family

A single zero-free disk works for all positive integer moments.
Inside its half-radius I may differentiate the resolvent series
term by term, with an absolutely summable majorant for each order.
-/
namespace SuperZeta.Moments
open UnitSpectrum OddScale Spectrum Filter Topology Metric
noncomputable section
local notation "Index" => Unit ⊕ (ℕ ⊕ ℕ)

def safe (r : ℝ) : Prop := 0 < r ∧ ∀ j, 2*r ≤ ‖squaredRoot j‖

theorem safe_exists : ∃ r, safe r := by
  have h0 : coupledDet 0 ≠ 0 := by rw [coupledDet_zero]; norm_num
  obtain ⟨R,hR,h⟩ := Metric.mem_nhds_iff.mp
    ((coupledDet_analytic 0).continuousAt.eventually_ne h0)
  refine ⟨R/2,half_pos hR,fun j => ?_⟩
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  by_contra! hf
  have hz : coupledDet (squaredRoot j) = 0 :=
    (coupledDet_zero_iff_unique_index dottie_spec levelHeight_spec _).mpr
      ⟨j,rfl, fun l hl => (RootBounds.family_injective _ levelHeight_spec hl).symm⟩
  exact h (mem_ball_zero_iff.mpr hf) hz

theorem distance {r : ℝ} (hr : safe r) {z : ℂ} (hz : z ∈ ball 0 r) (j : Index) :
    0 < ‖squaredRoot j - z‖ ∧ ‖squaredRoot j‖ ≤ 2 * ‖squaredRoot j - z‖ := by
  have h := norm_sub_norm_le (squaredRoot j) z
  have hh := mem_ball_zero_iff.mp hz
  constructor <;> linarith [hr.2 j,hr.1]

def kernel (n : ℕ) (j : Index) (z : ℂ) := ((squaredRoot j-z)⁻¹)^(n+1)
def resolvent (n : ℕ) (z : ℂ) := ∑' j, kernel n j z
def majorant (n : ℕ) (j : Index) := (2 * ‖squaredRoot j‖⁻¹)^(n+1)

theorem majorant_sum (n : ℕ) : Summable (majorant n) := by
  have h := root_majorant (show 1/2 < ((↑(n+1:ℕ)):ℝ) by
    push_cast; linarith [Nat.cast_nonneg (α:=ℝ) n])
  unfold majorant
  simpa only [mul_pow,Real.rpow_neg (norm_nonneg _),Real.rpow_natCast,inv_pow]
    using h.mul_left (2^(n+1))

theorem kernel_bound (n : ℕ) (j : Index) {r : ℝ} (hr : safe r) {z : ℂ}
    (hz : z ∈ ball 0 r) : ‖kernel n j z‖ ≤ majorant n j := by
  rw [kernel,majorant,norm_pow,norm_inv]
  apply pow_le_pow_left₀ (by positivity)
  rw [← div_eq_mul_inv,inv_eq_one_div,div_le_div_iff₀ (distance hr hz j).1
    (norm_pos_iff.mpr (root_ne_zero j)),one_mul]
  exact (distance hr hz j).2

theorem kernel_sum (n : ℕ) {r : ℝ} (hr : safe r) {z : ℂ} (hz : z ∈ ball 0 r) :
    Summable fun j => kernel n j z :=
  .of_norm_bounded (majorant_sum n) fun j => kernel_bound n j hr hz

theorem kernel_deriv (n : ℕ) (j : Index) {r : ℝ} (hr : safe r) {z : ℂ}
    (hz : z ∈ ball 0 r) : HasDerivAt (kernel n j) (((n:ℂ)+1)*kernel (n+1) j z) z := by
  have hn := norm_pos_iff.mp (distance hr hz j).1
  have h := (((hasDerivAt_id' z).const_sub (squaredRoot j)).inv hn).pow (n+1)
  convert h using 1
  · rfl
  simp only [kernel,Pi.inv_apply,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,neg_neg,one_div,← inv_pow]
  ring

theorem resolvent_deriv (n : ℕ) {r : ℝ} (hr : safe r) {z : ℂ} (hz : z ∈ ball 0 r) :
    HasDerivAt (resolvent n) (((n:ℂ)+1)*resolvent (n+1) z) z := by
  unfold resolvent
  rw [← tsum_mul_left]
  apply hasDerivAt_tsum_of_isPreconnected
    (g:=kernel n) (g':=fun j y => ((n:ℂ)+1)*kernel (n+1) j y)
    ((majorant_sum (n+1)).mul_left ‖(n:ℂ)+1‖) isOpen_ball
    (convex_ball (0:ℂ) r).isPreconnected (fun j _ hy => kernel_deriv n j hr hy)
    _ hz (kernel_sum n hr hz) hz
  intro j y hy
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (kernel_bound _ j hr hy) (norm_nonneg _)

end
end SuperZeta.Moments
#print axioms SuperZeta.Moments.safe_exists
#print axioms SuperZeta.Moments.distance
#print axioms SuperZeta.Moments.majorant_sum
#print axioms SuperZeta.Moments.kernel_bound
#print axioms SuperZeta.Moments.kernel_sum
#print axioms SuperZeta.Moments.kernel_deriv
#print axioms SuperZeta.Moments.resolvent_deriv
