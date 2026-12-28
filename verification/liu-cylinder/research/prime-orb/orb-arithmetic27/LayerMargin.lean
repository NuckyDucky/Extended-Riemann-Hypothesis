import LayerRow
import RateSupply

/-! ## An explicit sequence of margins with bounded total trim -/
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

def countR (i : ℕ) := (i:ℝ)+1
lemma count_pos (i : ℕ) : 0 < countR i := by unfold countR; positivity
lemma count_one (i : ℕ) : 1 ≤ countR i := by unfold countR; simp
lemma count_next (i : ℕ) : countR (i+1) = countR i + 1 := by simp [countR]

def tip (i : ℕ) := 3/8+1/(8*countR i)
def gap (i : ℕ) := 1/(64*countR i)
def ledge (i : ℕ) := tip i - gap i

lemma gap_pos (i : ℕ) : 0 < gap i := by unfold gap; have := count_pos i;positivity
lemma scale_unit (i : ℕ) : gap i ≤ 1/64 :=
  one_div_le_one_div_of_le (by norm_num) (by linarith only [count_one i])
lemma tip_eq (i : ℕ) : tip i = 3/8 + 8*gap i := by
  unfold tip gap
  ring
lemma tip_bound (i : ℕ) : 3/8 ≤ tip i ∧ tip i ≤ 1/2 := by
  rw [tip_eq]
  constructor <;> linarith only [gap_pos i,scale_unit i]
lemma ledge_min (i : ℕ) : 1/4 ≤ ledge i := by
  unfold ledge
  linarith only [(tip_bound i).1,scale_unit i]

lemma margin {i j : ℕ} (h : 2*(j+1) ≤ i+1) : tip i + gap i ≤ ledge j := by
  have h2 : 2*countR j ≤ countR i := by unfold countR; exact_mod_cast h
  have div : 2*gap i ≤ gap j := by
    have := count_pos i
    have := count_pos j
    unfold gap
    rw [← mul_div_assoc]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [h2]
  unfold ledge
  rw [tip_eq,tip_eq]
  linarith only [div,gap_pos i]

variable {c : ℝ}
def allowance (c : ℝ) := min (1/4) (c/8)
lemma allowance_pos (hc : 0 < c) : 0 < allowance c := lt_min (by norm_num) (by positivity)
def inset (c : ℝ) (i : ℕ) := allowance c / (countR i * countR (i+1))
lemma inset_pos (hc : 0 < c) (i : ℕ) : 0 < inset c i :=
  div_pos (allowance_pos hc) (mul_pos (count_pos _) (count_pos _))

lemma inset_bounds (hc : 0 < c) (i : ℕ) : inset c i ≤ 1/4 ∧ inset c i ≤ c/8 := by
  have le : inset c i ≤ allowance c := div_le_self (allowance_pos hc).le
    (one_le_mul_of_one_le_of_one_le (count_one i) (count_one _))
  exact le_min_iff.mp le

lemma inset_step (c : ℝ) (i : ℕ) :
    inset c i = allowance c / countR i - allowance c / countR (i+1) := by
  unfold inset
  rw [count_next]
  have := count_pos i
  field_simp
  ring

lemma total_loss (hc : 0 < c) (N : ℕ) : ∑ i : Fin N, 2*inset c i.val ≤ 1 := by
  have eq : ∑ i ∈ Finset.range N, inset c i = allowance c - allowance c/countR N := by
    induction N with
    | zero => simp [countR]
    | succ n ih =>
      rw [Finset.sum_range_succ,ih,inset_step c n]
      ring
  rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun i => inset c i),eq]
  have h := div_pos (allowance_pos hc) (count_pos N)
  linarith only [h,show allowance c ≤ 1/4 from min_le_left _ _]

def rad (hc : 0 < c) (i : ℕ) : Radius :=
  ⟨inset c i,inset_pos hc i,(inset_bounds hc i).1⟩
def mesh (c : ℝ) (i : ℕ) := inset c i / (2000 * countR i)
lemma mesh_pos (hc : 0 < c) (i : ℕ) : 0 < mesh c i :=
  div_pos (inset_pos hc i) (mul_pos (by norm_num) (count_pos _))

#print axioms margin
#print axioms ledge_min
#print axioms inset_bounds
#print axioms total_loss
#print axioms mesh_pos
end OrbArithmetic.Layers
