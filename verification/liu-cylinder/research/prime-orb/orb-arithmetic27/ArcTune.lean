import ArcTube

/-! ## Polynomial resolution and exact radius at the observed centers -/
noncomputable section
namespace OrbArithmetic.Points
open Filter Real NumberField FieldTarget
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High Activation.Extraction Activation.LowSensors
open OrbArithmetic.Windows
open scoped Topology Classical
set_option linter.concreteInstances false
set_option maxRecDepth 6000
set_option maxHeartbeats 950000
open private ample from OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Low.Final

def depth (C : ℕ) (m : ℝ) := (3*(C:ℝ)+1)*log m

lemma resolution {L B b m w : ℝ} (hL : 0 ≤ L)
    (hm : 16*L+100 ≤ m) (hb : 12*(L+8) ≤ b)
    (hB : 1 ≤ B) (hw : w ≤ b) (exactSize : exp (-w)*B^3 = 1/m) :
    ∃ r : Resolution, r.η = exp (-w) ∧ r.Tuned L B b := by
  let a := exp (-w)
  have ha : 0 < a := exp_pos _
  have hp : 0 < B := zero_lt_one.trans_le hB
  have hmp : 0 < m := by linarith only [hm,hL]
  have hl (j : ℕ) (hj : j ≤ 3) : a * B^j ≤ 1/m :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB hj) ha.le).trans_eq exactSize
  have hs : a ≤ 1/16 := by
    have := hl 0 (by decide)
    rw [pow_zero,mul_one] at this
    exact this.trans (one_div_le_one_div_of_le (by norm_num) (by linarith only [hm,hL]))
  have h₁ := hl 1 (by decide)
  rw [pow_one] at h₁
  have h₂ := hl 2 (by decide)
  have h₃ : a*B^3 = 1/m := exactSize
  have hv : L + B*(8*a) ≤ L+8 := by
    have hx : 1/m ≤ 1 := by rw [div_le_iff₀ hmp]; linarith only [hm,hL]
    linarith only [h₁,hx]
  refine ⟨⟨a,ha,hs⟩,rfl,by linarith only [hb,hL],hp,?_,?_,?_⟩
  · apply (le_div_iff₀ hp).mpr
    calc
      _ = (L+B*(8*a))*(4*(a*B^2))+8*(a*B^3) := by dsimp; ring
      _ ≤ (L+8)*(4*(1/m))+8*(1/m) := by
        rw [h₃]
        gcongr
      _ ≤ 1 := by field_simp; linarith only [hm,hL]
  · apply (le_div_iff₀ hp).mpr
    have h3 : exp (-(3*b)) ≤ a^3 := by
      change _ ≤ exp (-w)^3
      rw [← exp_natCast_mul]
      push_cast
      exact exp_le_exp.mpr (by linarith only [hw])
    have ha3 : a^3*B^3 ≤ 1/m :=
      (mul_le_mul_of_nonneg_right (pow_le_of_le_one ha.le
        (by linarith only [hs] : a ≤ 1) (by decide : 3 ≠ 0)) (by positivity : 0 ≤ B^3)).trans_eq h₃
    change 4*(L/a^2+B)*(exp (-(3*b))*(2*B))*B ≤ 1
    calc
      _ ≤ 4*(L/a^2+B)*(a^3*(2*B))*B := by gcongr
      _ = (8*L)*(a*B^2)+8*(a^3*B^3) := by field_simp; ring
      _ ≤ (8*L)*(1/m)+8*(1/m) := by gcongr
      _ ≤ 1 := by field_simp; linarith only [hm,hL]
  · exact (mul_le_mul_of_nonneg_right hv (by norm_num : (0:ℝ) ≤ 12)).trans
      (by rw [mul_comm]; exact hb)

lemma exact_size (C : ℕ) {m : ℝ} (hm : 0 < m) :
    exp (-(depth C m))*(m^C)^3 = 1/m := by
  unfold depth
  rw [exp_neg,add_mul,one_mul,exp_add,exp_log hm,
    show 3*(C:ℝ) = ↑(C*3:ℕ) by push_cast; ring,exp_natCast_mul,exp_log hm,pow_mul]
  field_simp

#print axioms resolution
#print axioms exact_size
end OrbArithmetic.Points
