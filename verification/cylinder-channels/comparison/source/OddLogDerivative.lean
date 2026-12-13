import OddResolvent
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# The determinant determines the resolvent on a disk

I take the logarithmic derivative of the product on the full index
set. The zero-free disk also controls the derivatives of every
reciprocal power.
-/
namespace SuperZeta.Moments
open UnitSpectrum OddScale Spectrum Filter Topology Metric
noncomputable section
local notation "Index" => Unit ⊕ (ℕ ⊕ ℕ)

def factor (j : Index) (z : ℂ) := 1 - z / squaredRoot j

theorem factor_product (r : ℝ) :
    MultipliableLocallyUniformlyOn factor (ball 0 r) := by
  have h : Summable fun j => ‖squaredRoot j‖⁻¹ := by
    simpa only [Real.rpow_neg (norm_nonneg _),Real.rpow_one] using
      root_majorant (show (1:ℝ)/2 < 1 by norm_num)
  change MultipliableLocallyUniformlyOn (fun j z => 1 + -(z / squaredRoot j)) (ball 0 r)
  apply Summable.multipliableLocallyUniformlyOn_one_add
    (f:=fun j z => -(z / squaredRoot j)) isOpen_ball (h.mul_left r) _
    (fun j => by fun_prop)
  exact .of_forall fun j z hz => by
    rw [norm_neg,norm_div,div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (mem_ball_zero_iff.mp hz).le (by positivity)

theorem log_factor {r : ℝ} (hr : safe r) {z : ℂ} (hz : z ∈ ball 0 r) (j : Index) :
    factor j z ≠ 0 ∧ logDeriv (factor j) z = -kernel 0 j z := by
  have hd := root_ne_zero j
  have hn := norm_pos_iff.mp (distance hr hz j).1
  have h : HasDerivAt (factor j) (-(1 / squaredRoot j)) z :=
    ((hasDerivAt_id' z).div_const (squaredRoot j)).const_sub 1
  have he : factor j z = (squaredRoot j - z)/squaredRoot j := by
    unfold factor
    rw [sub_div,div_self hd]
  constructor
  · rw [he]
    exact div_ne_zero hn hd
  · rw [logDeriv_apply,h.deriv,he,kernel,pow_one]
    field_simp

theorem determinant_resolvent {r : ℝ} (hr : safe r) {z : ℂ} (hz : z ∈ ball 0 r) :
    coupledDet z * resolvent 0 z = - deriv coupledDet z := by
  have h₁ : coupledDet z ≠ 0 := by
    intro he
    obtain ⟨j,rfl⟩ :=
      ((coupledDet_zero_iff_unique_index dottie_spec levelHeight_spec z).mp he).exists
    exact (norm_pos_iff.mp (distance hr hz j).1) (sub_self _)
  have hf : coupledDet = fun z => ∏' j, factor j z := funext determinant_product
  have hs : Summable (fun j => logDeriv (factor j) z) := by
    simp_rw [(fun j => (log_factor hr hz j).2)]
    exact (kernel_sum 0 hr hz).neg
  have ht : (∏' j, factor j z) ≠ 0 := by
    change (fun y => ∏' j, factor j y) z ≠ 0
    rw [← hf]
    exact h₁
  have hl := logDeriv_tprod_eq_tsum isOpen_ball hz (f:=factor)
    (fun j => (log_factor hr hz j).1) (fun j => by unfold factor; fun_prop) hs
    (factor_product r) ht
  rw [← hf, logDeriv_apply] at hl
  simp_rw [(fun j => (log_factor hr hz j).2),tsum_neg] at hl
  rw [div_eq_iff h₁] at hl
  rw [hl,resolvent]
  ring

theorem resolvent_iterated (n : ℕ) :
    iteratedDeriv n (resolvent 0) =ᶠ[𝓝 0] fun z => (n.factorial:ℂ) * resolvent n z := by
  obtain ⟨r,hr⟩ := safe_exists
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ]
    refine ih.deriv.trans ?_
    filter_upwards [ball_mem_nhds (0:ℂ) hr.1] with z hz
    rw [((resolvent_deriv n hr hz).const_mul (n.factorial:ℂ)).deriv, Nat.factorial_succ]
    push_cast
    ring

theorem resolvent_analytic : AnalyticAt ℂ (resolvent 0) 0 := by
  obtain ⟨r,hr⟩ := safe_exists
  have hd : DifferentiableOn ℂ (resolvent 0) (ball 0 r) :=
    fun _ hz => (resolvent_deriv 0 hr hz).differentiableAt.differentiableWithinAt
  exact hd.analyticOnNhd isOpen_ball _ (mem_ball_self hr.1)

end
end SuperZeta.Moments
#print axioms SuperZeta.Moments.factor_product
#print axioms SuperZeta.Moments.log_factor
#print axioms SuperZeta.Moments.determinant_resolvent
#print axioms SuperZeta.Moments.resolvent_iterated
#print axioms SuperZeta.Moments.resolvent_analytic
