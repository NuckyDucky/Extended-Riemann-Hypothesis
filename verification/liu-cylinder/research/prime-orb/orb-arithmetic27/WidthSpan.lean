import WidthShift

/-! ## Geometric lowering levels and a summable price -/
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
open scoped Classical

variable {K L A : Type} [Field K] [NumberField K] [Field A] [IsAlgClosed A]
  {n q d : ℕ} {P : ScaleParams} {s : Scale q P}
  {H : ColdPrice A} {i : K →+* A} {V : View Plane L} {S T : Sensors (𝓞 K) L}
  {z : Fin n → L → 𝓞 K} {B : Band} {a b h τ : ℝ}
variable {j m : ℕ} {w x y c t p : ℝ}

def span (b w : ℝ) (m : ℕ) := b / (w^m)^2

lemma span_pos (hb : 0 < b) (hw : exp 2 ≤ w) (m : ℕ) : 0 < span b w m := by
  have wp := (exp_pos 2).trans_le hw
  unfold span
  positivity

@[simp] lemma span_zero (b w : ℝ) : span b w 0 = b := by simp [span]

lemma span_anti (hb : 0 < b) (hw : exp 2 ≤ w) : Antitone (span b w) := by
  have wp : 1 ≤ w := (one_lt_exp_iff.mpr (by norm_num : (0:ℝ)<2)).le.trans hw
  intro m l h
  unfold span
  exact div_le_div_of_nonneg_left hb.le (by have := zero_lt_one.trans_le wp; positivity)
    (pow_le_pow_left₀ (by have := zero_lt_one.trans_le wp; positivity) (pow_le_pow_right₀ wp h) 2)

lemma split_decay (hw : exp 2 ≤ w) (m : ℕ) : (m:ℝ)/w^m ≤ decay m := by
  have wp := (exp_pos 2).trans_le hw
  rw [decay,exp_neg,← one_div,div_le_div_iff₀ (pow_pos wp m) (exp_pos _),one_mul]
  have h : (m:ℝ) ≤ exp m := by linarith only [add_one_le_exp (m:ℝ)]
  refine (mul_le_mul_of_nonneg_right h (exp_pos _).le).trans ?_
  rw [← exp_add,← mul_two,exp_natCast_mul]
  exact pow_le_pow_left₀ (exp_pos _).le hw _

lemma span_bill (hb : 0 < b) (hw : exp 2 ≤ w) (m : ℕ) {n : ℕ} :
    (span b w m - span b w (m+1)) *
      (4 * ((n:ℝ) * (decay m / span b w (m+1))) + n*((m:ℝ)/(b/w^m/2))) ≤
      (n:ℝ)*(4*w^2+2)*decay m := by
  have wp := (exp_pos 2).trans_le hw
  have md := decay_pos m
  have sp := span_pos hb hw (m+1)
  refine (mul_le_mul_of_nonneg_right (sub_le_self (span b w m) sp.le)
    (by positivity)).trans ?_
  rw [show span b w m * (4 * ((n:ℝ) * (decay m / span b w (m+1))) + n*((m:ℝ)/(b/w^m/2))) =
    (n:ℝ)*(4*w^2)*decay m + n*2*(m/w^m) by
      unfold span
      rw [pow_succ]
      field_simp; ring]
  linarith only [mul_le_mul_of_nonneg_left (split_decay hw m) (by positivity : 0 ≤ (n:ℝ)*2)]

lemma span_small (b : ℝ) (hw : exp 2 ≤ w) (ht : 0 < t) :
    ∃ m, span b w m ≤ t := by
  have wp : 1 < w := (one_lt_exp_iff.mpr (by norm_num : (0:ℝ)<2)).trans_le hw
  have grow : Tendsto (fun m : ℕ => (w^m)^2) atTop atTop := by
    exact (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp (tendsto_pow_atTop_atTop_of_one_lt wp)
  exact ((show Tendsto (span b w) atTop (𝓝 0) from
    tendsto_const_nhds.div_atTop grow).eventually (ge_mem_nhds ht)).exists

#print axioms span_anti
#print axioms split_decay
#print axioms span_bill
#print axioms span_small
end OrbArithmetic.Width
