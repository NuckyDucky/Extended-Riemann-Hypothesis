import Priced
import MultiGrid
import RecoveredView
noncomputable section
namespace Orbit23
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Activation
open OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
open NumberField Primes OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

open Filter Real FieldTarget AggregateReceiver SuperZetaResearch.Discriminant23SplitMass
local notation "K" => Discriminant23GaloisField

variable {q : ℕ} {P : ScaleParams}

def capacity (s : Scale q P) := (s.m:ℝ)^5 * exp ((radius P).inner * stock s / 12)
def remainder (s : Scale q P) := 36 / (radius P).inner / s.m + 18 / (s.m:ℝ)^3

theorem total (s : Scale q P) (E : Finset ℕ)
    (he : ∀ e ∈ E, 1 < e) (hl : ∀ e ∈ E, log e ≤ 2*(s.m:ℝ)^2)
    (hc : (E.card:ℝ) ≤ capacity s) : (∑ e ∈ E, late s e) ≤ remainder s := by
  have hr := (radius P).inner_pos
  have hm : 0 < (s.m:ℝ) := by exact_mod_cast s.m_pos
  let B := (36 / (radius P).inner / (s.m:ℝ)^6 + 18 / (s.m:ℝ)^8) *
    exp (-((radius P).inner * stock s) / 12)
  calc
    _ ≤ ∑ _e ∈ E, B := Finset.sum_le_sum fun e h =>
      late_bound s (by exact_mod_cast he e h : (1:ℝ) < e) (hl e h)
    _ = E.card * B := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ capacity s * B := mul_le_mul_of_nonneg_right hc (by unfold B; positivity)
    _ = remainder s := by
      unfold capacity B remainder
      rw [neg_div,exp_neg]
      field_simp
      <;> ring

theorem tiny : Tendsto (fun s : Scale q P => startup s + remainder s)
    (Scale.large q P) (nhds 0) := by
  have tm : Tendsto (fun s : Scale q P => (s.m:ℝ)) (Scale.large q P) atTop :=
    Scale.tendsto_m_real
  have tb : Tendsto (fun s : Scale q P => (s.b:ℝ)) (Scale.large q P) atTop :=
    Scale.tendsto_b_real
  have tu : Tendsto stock (Scale.large q P) atTop :=
    tendsto_exp_atTop.comp ((tendsto_log_atTop.comp tm).const_mul_atTop (delta_pos P))
  have a := (tendsto_const_nhds (x := (2:ℝ))).div_atTop
    ((tendsto_pow_atTop (by decide : 39 ≠ 0)).comp tb)
  have b := (tendsto_const_nhds (x := (16:ℝ))).div_atTop tm
  have c := (tendsto_const_nhds (x := (36:ℝ))).div_atTop tu
  have d := (tendsto_const_nhds (x := 36 / (radius P).inner)).div_atTop tm
  have e := (tendsto_const_nhds (x := (18:ℝ))).div_atTop
    ((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp tm)
  simpa only [zero_add, Function.comp_def, startup, remainder] using
    (((a.add b).add c).add (d.add e))

#print axioms total
#print axioms tiny
end Orbit23
