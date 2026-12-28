import RateSupply
import RateLength
import ArcInstall

/-! ## The actual area fixes the exponent and the number of cells -/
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
open MeasureTheory

variable {q d : ℕ} {P : ScaleParams} {s : Scale q P} {E τ : ℝ}

def slack (s : Scale q P) (d : ℕ) (E : ℝ) : ℝ :=
  s.H.logLength/d - E - 4*d - 13

def demand (s : Scale q P) (d k : ℕ) : ℝ :=
  s.H.logLength/d + log (16000*(s.H.logLength+1)) + 2*depth k s.m

lemma slack_exact (s : Scale q P) (hd : 0 < d) (E : ℝ) :
    required d E (slack s d E) = s.H.logLength := by
  rw [required_eq,slack]
  have h : (d:ℝ) ≠ 0 := by positivity
  field_simp
  ring

lemma debit {k : ℕ} {m : ℝ} (hm : 100 ≤ m) (hd : 0 < d) (he : 0 ≤ E) (ht : 0 ≤ τ) :
    E+reserve (tiles (fineRadius k m hm) d E τ) τ ≤
      E+1+τ+log (16000*(required d E τ+1))+2*depth k m := by
  let r := fineRadius k m hm
  let L := required d E τ
  have hL : 0 < L := required_pos hd he ht
  have hr := r.inner_pos
  have cmp : 8 * (L/(r.inner/2)+1) ≤ 16 * (L+1)/r.inner := by
    rw [div_div_eq_mul_div, mul_add,← mul_div_assoc,le_div_iff₀ hr,add_mul,div_mul_cancel₀ _ hr.ne']
    linarith only [r.inner_small]
  have pay := log_le_log (by positivity) cmp
  rw [log_div (by positivity) hr.ne'] at pay
  have eq : log r.inner = -2*depth k m - log 1000 := by
    change log (exp (-(depth k m))^2 / 1000) = _
    rw [log_div (by positivity) (by norm_num),log_pow,log_exp]
    push_cast
    ring
  have split : log (16000*(L+1)) = log (16*(L+1)) + log 1000 := by
    rw [← log_mul (by positivity) (by norm_num)]
    congr 1
    ring
  change E + (1+τ+log (8*(L/(r.inner/2)+1))) ≤ E+1+τ+log (16000*(L+1))+2*depth k m
  linarith only [pay,eq,split]

lemma area_debit {k : ℕ} (hm : 100 ≤ (s.m:ℝ)) (hd : 0 < d) (he : 0 ≤ E)
    (pos : 0 ≤ slack s d E) :
    E + reserve (tiles (fineRadius k s.m hm) d E (slack s d E)) (slack s d E) ≤ demand s d k := by
  refine (debit hm hd he pos).trans ?_
  rw [slack_exact s hd,demand,slack]
  linarith only [Nat.cast_nonneg (α := ℝ) d]

lemma slack_le (hd : 0 < d) (he : 0 ≤ E) : slack s d E ≤ 2*log s.b := by
  have d1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have a := (div_le_self (logLength_nonneg s.H) d1).trans (length_upper s)
  unfold slack
  linarith only [a,he,d1]

open private tlog eventually_log from OrbitSchedule
lemma demand_fits (q : ℕ) (P : ScaleParams) (hd : 0 < d) (k : ℕ) :
    ∀ᶠ s in Scale.large q P, demand s d k ≤ s.b := by
  filter_upwards [tlog.eventually (eventually_ge_atTop 1),
    eventually_log (48002+2*(3*(k:ℝ)+1))] with s hl hb
  have h : 1 ≤ log s.m := hl
  have d1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have a : s.H.logLength ≤ 2*log s.m :=
    (length_upper s).trans (mul_le_mul_of_nonneg_left (log_le_log
      (by exact_mod_cast s.b_pos) (by exact_mod_cast s.b_le_m)) (by norm_num))
  have b := div_le_self (logLength_nonneg s.H) d1
  have u := logLength_nonneg s.H
  have e := log_le_self (show 0 ≤ 16000*(s.H.logLength+1) by positivity)
  unfold demand depth
  linarith only [a,b,h,hb,e]

#print axioms slack_exact
#print axioms debit
#print axioms area_debit
#print axioms slack_le
#print axioms demand_fits
end OrbArithmetic.Points
