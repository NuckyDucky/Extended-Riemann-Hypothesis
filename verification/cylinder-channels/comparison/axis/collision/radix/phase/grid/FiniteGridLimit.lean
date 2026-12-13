import FiniteGridError

/-!
# A single sequence of finite polynomials

The base index is chosen before the field, the function and the
measurement errors. At stage k every point in the disk of radius k
uses the same list of k+1 measurements.
-/
noncomputable section
namespace FieldTarget.FiniteGrid
open Filter Topology Recovery
open Prefix (x rate)

theorem loss_zero (k : ℕ) : Tendsto (loss k) atTop (𝓝 0) := by
  have small : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have step (j : ℕ) : Tendsto (fun n => budget j * error j n * (k:ℝ)^j) atTop (𝓝 0) := by
    have h := tendsto_pow_const_mul_const_pow_of_lt_one j
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    simpa only [error,rate,zero_add,mul_zero,zero_mul] using
      ((h.add small).const_mul (budget j)).mul_const ((k:ℝ)^j)
  unfold loss
  simpa only [Finset.sum_const_zero] using
    (tendsto_finsetSum (Finset.range (k+1)) (fun j _ => step j))

theorem exists_stage (k : ℕ) : ∃ n : ℕ, k+8 ≤ n ∧ loss k n < rate k :=
  ((eventually_ge_atTop (k+8)).and ((loss_zero k).eventually
    (gt_mem_nhds (Prefix.rate_pos k)))).exists

open scoped Classical in
def stage (k : ℕ) := Nat.find (exists_stage k)

theorem stage_spec (k : ℕ) : k+8 ≤ stage k ∧ loss k (stage k) < rate k := by
  classical
  exact Nat.find_spec (exists_stage k)

def approximation (u : ℕ → ℂ) (k : ℕ) := poly u k (stage k)
def limit (u : ℕ → ℂ) (s : ℂ) := limUnder atTop (fun k => approximation u k s)

variable {H : ℂ → ℂ} {u : ℕ → ℂ}

/-- A common error bound at every point of the growing disk. -/
theorem disk (h : Differentiable ℂ H) (a : Accurate H u) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ k : ℕ in atTop, ∀ s : ℂ, ‖s-1‖ ≤ k →
      ‖approximation u k s - ∑ j ∈ Finset.range (k+1), taylor H j * (s-1)^j‖ ≤ L * rate k := by
  obtain ⟨C,hC,good⟩ := a
  have hm : 0 ≤ mass H := tsum_nonneg (fun _ => norm_nonneg _)
  obtain ⟨b,hb⟩ := eventually_atTop.1 good
  refine ⟨C+mass H,add_nonneg hC hm,?_⟩
  filter_upwards [eventually_ge_atTop b] with k hk
  intro s hs
  obtain ⟨hn,hsmall⟩ := stage_spec k
  have hits (m) (hle : stage k ≤ m) := hb m (by omega)
  exact (polynomial_error h hC (by omega : 0 < stage k) hits hs).trans
    (mul_le_mul_of_nonneg_left hsmall.le (add_nonneg hC hm))

theorem convergence (h : Differentiable ℂ H) (a : Accurate H u) (s : ℂ) :
    Tendsto (fun k => approximation u k s) atTop (𝓝 (H s)) := by
  let T := fun k : ℕ => ∑ j ∈ Finset.range (k+1), taylor H j * (s-1)^j
  have ht : Tendsto T atTop (𝓝 (H s)) :=
    (expansion h s).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  obtain ⟨L,_,late⟩ := disk h a
  have he : Tendsto (fun k => approximation u k s - T k) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hsmall : Tendsto (fun k => L * rate k) atTop (𝓝 0) := by
      simpa only [mul_zero] using Prefix.rate_zero.const_mul L
    refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ hsmall
    filter_upwards [late,tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖s-1‖)]
      with k h₁ h₂ using h₁ s h₂
  simpa only [sub_add_cancel,zero_add] using he.add ht

theorem limit_eq (h : Differentiable ℂ H) (a : Accurate H u) : limit u = H :=
  funext fun s => (convergence h a s).limUnder_eq

end FieldTarget.FiniteGrid
end

#print axioms FieldTarget.FiniteGrid.loss_zero
#print axioms FieldTarget.FiniteGrid.exists_stage
#print axioms FieldTarget.FiniteGrid.stage_spec
#print axioms FieldTarget.FiniteGrid.disk
#print axioms FieldTarget.FiniteGrid.convergence
#print axioms FieldTarget.FiniteGrid.limit_eq
