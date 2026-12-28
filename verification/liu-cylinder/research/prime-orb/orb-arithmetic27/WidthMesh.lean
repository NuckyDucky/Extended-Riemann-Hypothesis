import WidthSpread

/-! ## The mesh price stays within one of its limiting slope -/
/-! ## A receiver with a price for the width left uncovered -/
noncomputable section
namespace OrbArithmetic.Width
open Filter Real Topology NumberField FieldTarget
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High
set_option linter.concreteInstances false
set_option maxRecDepth 5000
set_option maxHeartbeats 950000
open OrbArithmetic.Windows

lemma mesh (j : ℕ) {D : ℝ} (hD : 0 < D) :
    ∃ (m : ℕ) (e c : ℝ), 0 < e ∧ 1 < c ∧ exp D ≤ c^m ∧
      (tilt j+e)*(2*c^3+c^2*(m*(c-1))) ≤ tilt j * D + 1 := by
  let w := D+1
  let e := 1/8/(D+3)
  have ep : 0 < e := by unfold e; positivity
  have wp : 0 < w := by unfold w; positivity
  have h : (tilt j+e)*(2*(1:ℝ)^3+1^2*w) < tilt j*D+1 := by
    have eq : e*(D+3) = 1/8 := div_mul_cancel₀ _ (by positivity)
    unfold w
    linarith only [eq,tilt_high j]
  have more : exp D < exp w := exp_lt_exp.mpr (lt_add_one D)
  have lim : Tendsto (fun m : ℕ => 1+w/(m:ℝ)) atTop (𝓝 (1:ℝ)) := by
    simpa using ((tendsto_const_nhds (x := w)).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_add 1
  have ends := (tendsto_one_add_div_pow_exp w).eventually (lt_mem_nhds more)
  have bills := (((lim.pow 3).const_mul 2).add ((lim.pow 2).mul_const w)).const_mul (tilt j+e)
  obtain ⟨m,hm,ends,bill⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (ends.and (bills.eventually (gt_mem_nhds h)))).exists
  have mp : 0 < (m:ℝ) := by exact_mod_cast hm
  let c := 1+w/(m:ℝ)
  change exp D < c^m at ends
  change (tilt j+e)*(2*c^3+c^2*w) < tilt j*D+1 at bill
  refine ⟨m,e,c,ep,lt_add_of_pos_right _ (div_pos wp mp),ends.le,?_⟩
  rw [show (m:ℝ)*(c-1) = w by unfold c; rw [add_sub_cancel_left,mul_div_cancel₀ _ mp.ne']]
  exact bill.le

#print axioms mesh
end OrbArithmetic.Width
