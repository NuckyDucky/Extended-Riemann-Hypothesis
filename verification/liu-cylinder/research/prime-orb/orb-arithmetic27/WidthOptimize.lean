import WidthSupply

/-! ## Optimize the slope at a given deficit -/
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



def index (x : ℝ) : ℕ := ⌈log (1+x)⌉₊ + 6

def cost (d : ℕ) (x : ℝ) : ℝ :=
  d*x/100 + (2*(d:ℝ)+1)*log (1+x)/100 + ((d:ℝ)+3)^2/16

variable {x : ℝ}
lemma small_decay (hx : 0 ≤ x) : decay (index x)*(1+x) ≤ 1/64 := by
  have hp : 0 < 1+x := by positivity
  have h : (64:ℝ) ≤ exp 6 := by
    have q := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
      (by linarith only [add_one_le_exp 1] : (2:ℝ) ≤ exp 1) 6
    rw [← exp_natCast_mul] at q
    norm_num at q
    exact q
  have one : (1+x) * 64 ≤ exp (index x) := by
    refine le_trans (mul_le_mul_of_nonneg_left h hp.le) ?_
    rw [← exp_log hp,← exp_add]
    apply exp_le_exp.mpr
    simp only [index,Nat.cast_add,Nat.cast_ofNat]
    exact add_le_add (Nat.le_ceil _) le_rfl
  rw [decay,exp_neg,← div_eq_inv_mul,div_le_div_iff₀ (exp_pos _) (by norm_num),one_mul]
  exact one

lemma index_le (hx : 0 ≤ x) : (index x:ℝ) ≤ log (1+x)+7 := by
  have h := Nat.ceil_lt_add_one (log_nonneg (le_add_of_nonneg_right hx))
  unfold index
  push_cast
  linarith only [h]

theorem optimize (d : ℕ) (hx : 0 ≤ x) :
    bill (index x) (demand d (index x) x) ≤ cost d x := by
  let j := index x
  let F := demand d j x + j + log 32
  have hj : (j:ℝ) ≤ log (1+x)+7 := index_le hx
  have hj' : (j:ℝ) ≤ x+7 := by linarith only [hj,log_le_sub_one_of_pos (by positivity : 0 < 1+x)]
  have hd : 0 ≤ (d:ℝ) := by positivity
  have hlog : log 32 ≤ 31 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 32)]
  have first : F ≤ d*x + (2*d+1:ℝ)*log (1+x) + 4*(d:ℝ)^2 + 29*d + 38 := by
    unfold F demand
    linarith only [hj,mul_le_mul_of_nonneg_left hj hd,hlog]
  have second : F ≤ (1+x)*(4*(d:ℝ)^2 + 32*d + 39) := by
    unfold F demand
    linarith only [hj',mul_le_mul_of_nonneg_left hj' hd,hlog,hx,mul_nonneg hd hx,
      mul_nonneg (sq_nonneg (d:ℝ)) hx]
  have third : decay j * F ≤ 1/64*(4*(d:ℝ)^2+32*d+39) := by
    refine (mul_le_mul_of_nonneg_left second (decay_pos j).le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (small_decay hx) (by positivity)
  change (1/100+decay j/8)*F ≤ _
  unfold cost
  linarith only [first,third,hd,sq_nonneg (d:ℝ)]

#print axioms small_decay
#print axioms optimize
end OrbArithmetic.Width
