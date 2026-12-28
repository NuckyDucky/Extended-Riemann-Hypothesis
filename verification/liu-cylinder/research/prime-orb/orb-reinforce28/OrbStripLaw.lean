module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! ## A choice of strip width and slope paid from one geometric sum

Here d is a positive real degree, x a step size. Appending a strip of
log length 2dx pays an extra 2x of margin. Spend x to lower the slope
and x to make costs contract. A small enough physical endpoint makes
the charge from all earlier sensors fit the remaining budget.
-/

@[expose] public section
noncomputable section
namespace PrimeOrb.Strips
open Real
set_option maxHeartbeats 800000

def length (d x : ℝ) := 2*d*x
def ratio (d x : ℝ) := exp (-length d x)
def tail (x : ℝ) (j : ℕ) := exp (-(j:ℝ)*x)
def unit (x : ℝ) := 1-exp (-x)
def drop (x : ℝ) (j : ℕ) := tail x j * unit x
def tilt (x : ℝ) (j : ℕ) := (1 + tail x j)/8
def left (d x : ℝ) (j : ℕ) (b : ℝ) := ratio d x * drop x j * b / 16
def margin (R x : ℝ) (j : ℕ) := R + 2*(j:ℝ)*x
def scaleFee (d x : ℝ) := exp (length d x) / (unit x)^2
def fee (d x R : ℝ) := 64 * scaleFee d x * exp (1-R)
def pick (d : ℝ) := log (1+1/d)

variable {d x R b n : ℝ}

lemma pos_ratio (d x : ℝ) : 0 < ratio d x := exp_pos _
lemma lt_ratio (hd : 0 < d) (hx : 0 < x) : ratio d x < 1 :=
  exp_lt_one_iff.mpr (neg_lt_zero.mpr (by unfold length;positivity))
lemma pos_tail (x : ℝ) (j : ℕ) : 0 < tail x j := exp_pos _
lemma tail_le (j : ℕ) (hx : 0 < x) : tail x j ≤ 1 :=
  exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by simp) hx.le)
lemma pos_unit (hx : 0 < x) : 0 < unit x :=
  sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hx))
lemma pos_drop (j : ℕ) (hx : 0 < x) : 0 < drop x j :=
  mul_pos (pos_tail _ _) (pos_unit hx)
lemma start (x : ℝ) : tail x 0 = 1 := by simp [tail]
lemma tail_succ (j : ℕ) (x : ℝ) : tail x (j+1) = tail x j * exp (-x) := by
  unfold tail
  rw [← exp_add]
  push_cast
  congr 1
  ring

lemma release (j : ℕ) (x : ℝ) : tail x j - tail x (j+1) = drop x j := by
  rw [tail_succ,drop,unit]; ring

lemma tilt_low (j : ℕ) (x : ℝ) : 1/8 ≤ tilt x j := by
  unfold tilt
  linarith only [pos_tail x j]

lemma tilt_high (j : ℕ) (hx : 0 < x) : tilt x j ≤ 1/4 := by
  unfold tilt
  linarith only [tail_le j hx]

lemma slope_gap (j : ℕ) (x : ℝ) : (tilt x j - tilt x (j+1))*8 = drop x j := by
  unfold tilt
  linarith only [release j x]

lemma tilt_fall (j : ℕ) (hx : 0 < x) : tilt x (j+1) ≤ tilt x j := by
  linarith only [slope_gap j x,pos_drop j hx]

lemma left_pos (d : ℝ) (j : ℕ) (hx : 0 < x) (hb : 0 < b) : 0 < left d x j b :=
  div_pos (mul_pos (mul_pos (pos_ratio d x) (pos_drop j hx)) hb) (by norm_num)

lemma left_le (j : ℕ) (hd : 0 < d) (hx : 0 < x) (hb : 0 < b) : left d x j b ≤ b := by
  have bound : drop x j ≤ 1 := by linarith only [release j x,tail_le j hx,pos_tail x (j+1)]
  have small := mul_le_of_le_one_left (pos_drop j hx).le (lt_ratio hd hx).le
  unfold left
  linarith only [mul_le_of_le_one_left hb.le (small.trans bound),hb]

lemma pos_fee (d R : ℝ) (hx : 0 < x) : 0 < fee d x R := by
  have := pos_unit hx
  unfold fee scaleFee
  positivity

lemma threshold (hd : 0 < d) : 0 < pick d :=
  log_pos (lt_add_of_pos_right _ (by positivity))

lemma picked (hd : 0 < d) : unit (pick d) = 1/(d+1) := by
  unfold unit pick
  rw [exp_neg,exp_log (by positivity)]
  field_simp
  ring

lemma fee_picked (hd : 0 < d) :
    scaleFee d (pick d) = exp (length d (pick d)) * (d+1)^2 := by
  rw [scaleFee,picked hd]
  field_simp

lemma length_le_two (hd : 0 < d) : length d (pick d) ≤ 2 := by
  have h := log_le_sub_one_of_pos (show 0 < 1 + 1/d by positivity)
  have h' : pick d ≤ 1/d := by unfold pick; linarith only [h]
  calc
    _ ≤ 2*d*(1/d) := mul_le_mul_of_nonneg_left h' (by positivity)
    _ = 2 := by field_simp

lemma fee_le (hd : 0 < d) : scaleFee d (pick d) ≤ exp 2 * (d+1)^2 := by
  rw [fee_picked hd]
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (length_le_two hd)) (sq_nonneg _)

theorem strip_exact (j : ℕ) (hx : 0 < x) (hb : 0 < b) (d R n : ℝ) :
    4 * exp (-(margin R x j-1)) * (n * (b / left d x j b)) =
      fee d x R * drop x j * n := by
  have hu := pos_unit hx
  have ht := pos_tail x j
  have h1 : exp (-(margin R x j-1)) = exp (1-R) * (tail x j)^2 := by
    rw [pow_two,tail,← exp_add,← exp_add,margin]
    congr 1
    ring
  rw [h1,left,ratio,exp_neg,fee,scaleFee,drop]
  field_simp
  ring

#print axioms release
#print axioms strip_exact
#print axioms fee_picked
#print axioms fee_le
end PrimeOrb.Strips
