import LayerCubic
import LayerSplit

/-! ## A summable price independent of the number of intervals -/
noncomputable section
namespace OrbArithmetic.Layers
open Filter Real NumberField FieldTarget
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High Activation.Extraction Activation.LowSensors
open OrbArithmetic.Windows
open scoped Topology Classical
set_option linter.concreteInstances false
set_option maxRecDepth 6000
set_option maxHeartbeats 950000
open MeasureTheory
open OrbArithmetic.Points

variable {c : ℝ} {d D N : ℕ}

def debit (c : ℝ) (d D i : ℕ) :=
  (factor c * exp (credit c d)) *
    (countR i ^ 3 * exp (-(credit c d / D)*countR i))

lemma debit_nonneg (hc : 0 < c) (d D i : ℕ) : 0 ≤ debit c d D i := by
  have := factor_pos hc
  have := count_pos i
  unfold debit
  positivity

lemma debit_sum (hc : 0 < c) (hd : 0 < d) (hD : 2 ≤ D) :
    Summable (debit c d D) := by
  have h := Real.summable_pow_mul_exp_neg_nat_mul 3
    (div_pos (credit_pos hc hd) (show (0:ℝ) < D by exact_mod_cast (show 0 < D by omega)))
  have h' := (summable_nat_add_iff 1).mpr h
  refine (h'.mul_left (factor c * exp (credit c d))).congr (fun i => ?_)
  simp only [debit,countR,Nat.cast_add,Nat.cast_one]

lemma exponential {r : ℝ} (hr : 0 < r) (hD : 2 ≤ D) (i : ℕ) :
    exp (-(r * ↑(i/D))) ≤ exp r * exp (-(r/D)*countR i) := by
  have hd : 0 < D := by omega
  have hp : (0:ℝ) < D := by exact_mod_cast hd
  have h : countR i ≤ (D:ℝ) * ((↑(i/D):ℝ) + 1) := by
    unfold countR
    exact_mod_cast (Nat.lt_mul_div_succ i hd : i + 1 ≤ D * (i/D + 1))
  rw [← exp_add,exp_le_exp,neg_mul,div_mul_eq_mul_div]
  have k : r * countR i / (D:ℝ) ≤ r * ((↑(i/D):ℝ)+1) := by
    rw [div_le_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_left h hr.le]
  linarith only [k]

lemma Row.debit_bound (R : Row c N) (hd : 0 < d) (hD : 2 ≤ D) :
    ∑ i, (R.size i:ℝ)*exp (-(credit c d * ↑(i.val/D))) ≤ ∑' i, debit c d D i := by
  refine le_trans (b := ∑ i : Fin N, debit c d D i.val) ?_ ?_
  · apply Finset.sum_le_sum
    intro i _
    refine (mul_le_mul (R.size_bound i) (exponential (credit_pos R.pos hd) hD i)
      (exp_pos _).le (by have := factor_pos R.pos;have := count_pos i;positivity)).trans_eq ?_
    unfold debit
    ring
  · rw [Fin.sum_univ_eq_sum_range (debit c d D)]
    exact (debit_sum R.pos hd hD).sum_le_tsum _ (fun i _ => debit_nonneg R.pos _ _ i)

def toll (c : ℝ) (d D : ℕ) := 1 + log (1+8 * ∑' i, debit c d D i)
lemma toll_one (hc : 0 < c) (d D : ℕ) : 1 ≤ toll c d D := by
  have h : 0 ≤ ∑' i, debit c d D i := tsum_nonneg (debit_nonneg hc d D)
  exact le_add_of_nonneg_right (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))

theorem Row.bill (R : Row c N) (hd : 0 < d) (hD : 2 ≤ D) (τ : ℝ) :
    8 * ∑ i, (R.size i:ℝ)*exp (-(toll c d D + τ + credit c d * ↑(i.val/D) - 1)) ≤
      exp (-τ) := by
  have main := R.debit_bound hd hD
  have hn : 0 ≤ ∑' i, debit c d D i := tsum_nonneg (debit_nonneg R.pos d D)
  let Z := 1+8 * ∑' i, debit c d D i
  have hp : 0 < Z := by unfold Z;positivity
  have eq (a : ℝ) : exp (-(toll c d D + τ + a - 1)) = exp (-a) * (exp (-τ)/Z) := by
    rw [show exp (-τ)/Z = exp (-τ - log Z) by rw [exp_sub,exp_log hp], ← exp_add]
    change exp (-(1 + log Z + τ + a - 1)) = _
    congr 1
    ring
  simp_rw [eq,← mul_assoc]
  rw [← Finset.sum_mul,← mul_assoc,mul_div_assoc',div_le_iff₀ hp,mul_comm (exp (-τ))]
  exact mul_le_mul_of_nonneg_right (by unfold Z;linarith only [main]) (exp_pos _).le

#print axioms debit_sum
#print axioms exponential
#print axioms Row.debit_bound
#print axioms toll_one
#print axioms Row.bill
end OrbArithmetic.Layers
