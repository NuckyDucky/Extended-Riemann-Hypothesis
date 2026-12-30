import LayerBand

/-! ## A single fixed split interval supplies support at all later rows -/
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

variable {c : ℝ} {N D d : ℕ} {w : Nat.Primes → ℝ}
def base (hc : 0 < c) : Band where
  intervals := {(1,exp (c/2))}
  pos := by simp
  lt := by simp [half_pos hc]
  separated := by simp
def credit (c : ℝ) (d : ℕ) := c / 2 / d / 2
lemma credit_pos (hc : 0 < c) (hd : 0 < d) : 0 < credit c d := by
  unfold credit
  positivity

def prior (D : ℕ) (i : Fin N) : Finset (Fin N) :=
  Finset.Iio (⟨i.val/D, (Nat.div_le_self _ _).trans_lt i.isLt⟩ : Fin N)
lemma prior_card (D : ℕ) (i : Fin N) : (prior D i).card = i.val/D :=
  Fin.card_Iio _

lemma prior_le {i j : Fin N} (hD : 2 ≤ D) (hj : j ∈ prior D i) :
    2*(j.val+1) ≤ i.val+1 ∧ j.val + D ≤ i.val := by
  have h : j.val+1 ≤ i.val/D := Finset.mem_Iio.mp hj
  have le := (Nat.le_div_iff_mul_le (show 0 < D by omega)).mp h
  have hh := Nat.mul_le_mul_left (j.val+1) hD
  have hm := Nat.mul_le_mul_left j.val hD
  rw [Nat.add_mul,one_mul] at le hh
  omega

lemma den_range (hc : 0 < c) (hd : 0 < d) (den : Density d w) :
    ∃ D : ℕ, 2 ≤ D ∧ ∀ x : ℝ, 0 < x → log x ≤ 2*c - D*c →
      credit c d ≤ (base hc).weight x w := by
  have hL : (base hc).logLength = c/2 := by simp [base,Band.logLength]
  have gr := den (base hc) (credit c d) (by rw [hL];exact half_lt_self (by positivity))
  obtain ⟨v,hv,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp gr
  obtain ⟨m,hm⟩ := exists_nat_gt (-log v / c)
  refine ⟨m+2,by omega,fun x hx h => hsub ⟨hx,?_⟩⟩
  apply (log_lt_log_iff hx hv).mp
  push_cast at h
  linarith only [h,(div_lt_iff₀ hc).mp hm]

namespace Row
variable {c : ℝ} {N : ℕ} (R : Row c N)
variable {i j : Fin N} {I : Finset (Fin N)} {x : ℝ}
lemma has_credit (hD : 2 ≤ D) (hj : j ∈ prior D i)
    (hx : 0 < x) (h : log x ∈ Set.Icc (R.start i) (R.start i + R.width i)) :
    log (x/exp (R.lo j)) ≤ 2*c - D*c := by
  have hi := (prior_le hD hj).2
  have ji : j ≤ i := Fin.le_iff_val_le_val.mpr (by omega)
  have eq : (D:ℝ) ≤ i.val - (j.val:ℝ) := by
    rw [le_sub_iff_add_le,add_comm]
    exact_mod_cast hi
  rw [log_div hx.ne' (exp_pos _).ne',log_exp]
  linarith only [R.distance ji,mul_le_mul_of_nonneg_right eq R.pos.le,
    h.2,R.high i,R.above j]

lemma in_prior (j : Fin N) (hx : 0 < x) {p : Nat.Primes}
    (hp : p ∈ (base R.pos).primes (x/exp (R.lo j))) :
    log (x*p.val) ∈ Set.Icc (R.lo j) (R.hi j) := by
  obtain ⟨u,hu,h⟩ := (base R.pos).mem_carrier.mp ((base R.pos).mem_primes.mp hp)
  simp only [base,Finset.mem_singleton] at hu
  subst u
  have h1 : 1 ≤ x*p.val / exp (R.lo j) := by rw [mul_div_right_comm]; exact h.1
  have h2 : x*p.val / exp (R.lo j) ≤ exp (c/2) := by rw [mul_div_right_comm]; exact h.2
  have hy : 0 < x*p.val := mul_pos hx (by exact_mod_cast p.property.pos)
  have he := exp_pos (R.lo j)
  have l := log_nonneg h1
  have u := (log_le_iff_le_exp (div_pos hy he)).mpr h2
  rw [log_div hy.ne' he.ne',log_exp] at l u
  constructor <;> linarith only [l,u,R.room j]
end Row

#print axioms prior_le
#print axioms prior_card
#print axioms den_range
#print axioms Row.has_credit
#print axioms Row.in_prior
end OrbArithmetic.Layers
