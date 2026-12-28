import ArcBand
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! ## Sum the actual trim losses before applying Markov -/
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
open scoped ENNReal
variable {q : ℕ} {P : ScaleParams}

private def shifted (s : Scale q P) (p : Nat.Primes) :=
  (fun z => z + log p.val) ⁻¹' missing s

private lemma ms (s : Scale q P) (p : Nat.Primes) : MeasurableSet (shifted s p) :=
  ((logs_measurable _).diff (logs_measurable _)).preimage
    (measurable_id.add_const _)

private def ticket (s : Scale q P) (p : Nat.Primes) :=
  (shifted s p).indicator (fun _ => ENNReal.ofReal (s.m*(log p.val / p.val)))

private lemma ticket_meas (s : Scale q P) (p : Nat.Primes) : Measurable (ticket s p) :=
  measurable_const.indicator (ms _ _)

private lemma translate (s : Scale q P) (p : Nat.Primes) :
    ∫⁻ z, ticket s p z ≤ ENNReal.ofReal (s.m*(log p.val / p.val)) *
      ENNReal.ofReal (1/(s.m:ℝ)^3) := by
  rw [ticket,lintegral_indicator_const (ms _ _),shifted,measure_preimage_add_right]
  exact mul_le_mul' le_rfl (missing_le s)

private lemma one_ticket (s : Scale q P) (w : Nat.Primes → ℝ)
    (hw : ∀ p, w p ≤ log p.val / p.val) (S : Finset Nat.Primes)
    (z : ℝ) (hz : s.L.primes (exp z) ⊆ S)
    (hi : 1/(s.m:ℝ) ≤ s.L.weight (exp z) w - s.core.weight (exp z) w) :
    1 ≤ ∑ p ∈ S, ticket s p z := by
  let T := s.L.primes (exp z) \ s.core.primes (exp z)
  have sub : s.core.primes (exp z) ⊆ s.L.primes (exp z) := fun _ h =>
    s.L.mem_primes.mpr (s.regL.core_subset (s.core.mem_primes.mp h))
  have e : s.L.weight (exp z) w - s.core.weight (exp z) w = ∑ p ∈ T, w p := by
    exact (Finset.sum_sdiff_eq_sub sub).symm
  have hm : 0 < (s.m:ℝ) := by exact_mod_cast s.m_pos
  rw [e,div_le_iff₀ hm,mul_comm,Finset.mul_sum] at hi
  have ht : T ⊆ S := Finset.sdiff_subset.trans hz
  have cmp : 1 ≤ ∑ p ∈ T, s.m*(log p.val / p.val) :=
    hi.trans (Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hw p) hm.le)
  have le := ENNReal.ofReal_le_ofReal cmp
  rw [ENNReal.ofReal_one,ENNReal.ofReal_sum_of_nonneg
    (fun p _ => mul_nonneg hm.le (div_nonneg
      (log_nonneg (by exact_mod_cast p.property.one_lt.le)) (Nat.cast_nonneg _)))] at le
  refine le.trans (le_trans ?_ (Finset.sum_le_sum_of_subset ht (f := fun p => ticket s p z)))
  apply Finset.sum_le_sum
  intro p hp
  obtain ⟨hl,hc⟩ := Finset.mem_sdiff.mp hp
  have haveShift : z ∈ shifted s p := by
    change exp (z + log p.val) ∈ s.L.carrier ∧ exp (z + log p.val) ∉ s.core.carrier
    rw [exp_add,exp_log (by exact_mod_cast p.property.pos)]
    exact ⟨s.L.mem_primes.mp hl,fun h => hc (s.core.mem_primes.mpr h)⟩
  rw [ticket,Set.indicator_of_mem haveShift]

theorem trim_volume (s : Scale q P) (w : Nat.Primes → ℝ) (hw : ∀ p, w p ≤ log p.val / p.val)
    (S : Finset Nat.Primes) (D : Set ℝ) (hD : ∀ z ∈ D, s.L.primes (exp z) ⊆ S) :
    volume {z ∈ D | 1/(s.m:ℝ) ≤ s.L.weight (exp z) w - s.core.weight (exp z) w} ≤
      ENNReal.ofReal (s.m * (∑ p ∈ S, log p.val / p.val) * (1/(s.m:ℝ)^3)) := by
  have hh : Measurable (fun z => ∑ p ∈ S, ticket s p z) :=
    Finset.measurable_sum _ (fun p _ => ticket_meas s p)
  have mk := mul_meas_ge_le_lintegral (μ := volume) hh 1
  rw [one_mul,lintegral_finsetSum S (fun p _ => ticket_meas s p)] at mk
  refine le_trans (measure_mono fun z hz => one_ticket s w hw S z
    (hD z hz.1) hz.2) (mk.trans ?_)
  refine le_trans (Finset.sum_le_sum (fun p _ => translate s p)) ?_
  have hp (p : Nat.Primes) : 0 ≤ s.m * (log p.val / p.val) :=
    mul_nonneg (Nat.cast_nonneg _) (div_nonneg
      (log_nonneg (by exact_mod_cast p.property.one_lt.le)) (Nat.cast_nonneg _))
  rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun p _ => hp p),Finset.mul_sum,
    ← ENNReal.ofReal_mul (Finset.sum_nonneg (fun p _ => hp p))]

#print axioms trim_volume
end OrbArithmetic.Points
