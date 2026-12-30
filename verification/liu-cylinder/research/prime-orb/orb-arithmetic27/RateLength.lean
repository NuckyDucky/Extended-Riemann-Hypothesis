import ArcBand
import ArcMass

/-! ## Translated high sets and the full logarithmic length of H -/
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

variable {q d : ℕ} {P : ScaleParams} {s : Scale q P}

lemma length_lower (s : Scale q P) : P.c^2 * log s.m ≤ s.H.logLength := by
  calc
    _ = (P.c*log s.m)*P.c := by ring
    _ ≤ (s.H.card:ℝ)*P.c := mul_le_mul_of_nonneg_right s.regH.le_card P.c_pos.le
    _ = ∑ _ ∈ s.H.intervals, P.c := by rw [Finset.sum_const,nsmul_eq_mul]; rfl
    _ ≤ _ := Finset.sum_le_sum s.regH.length

lemma length_upper (s : Scale q P) : s.H.logLength ≤ 2*log s.b := by
  have b : 0 < (s.b:ℝ) := by exact_mod_cast s.b_pos
  have l : 0 ≤ log (s.b:ℝ) := log_nonneg (by exact_mod_cast s.b_pos)
  have sub : logs s.H ⊆ Set.Icc (-log s.b) (log s.b) := by
    intro z hz
    obtain ⟨a,c⟩ := s.regH.subset (show exp z ∈ s.H.carrier from hz)
    rw [one_div,← exp_log b,← exp_neg] at a
    exact ⟨exp_le_exp.mp a,(le_log_iff_exp_le b).mpr c⟩
  have vol := measure_mono (μ := volume) sub
  rw [volume_logs,Real.volume_Icc,show log s.b - -log s.b = 2 * log s.b by ring,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at vol
  exact vol

lemma exponent_limit (s : Scale q P) : P.c^2 * P.J ≤ 2 := by
  have b : 0 < log s.b := log_pos (by exact_mod_cast (show 1 < s.b from s.b_ge))
  have bound := (length_lower s).trans (length_upper s)
  rw [s.m_eq,Nat.cast_pow,log_pow,← mul_assoc] at bound
  exact (mul_le_mul_iff_left₀ b).mp bound

lemma band_volume {w : Nat.Primes → ℝ} {F : ℝ}
    (high : ∀ u ∈ s.H.carrier, log q/d + F/s.m ≤ s.core.weight (u/s.X) w) :
    ENNReal.ofReal s.H.logLength ≤ volume (spike s d w F) := by
  have sub : (fun z : ℝ => z + log s.X) ⁻¹' logs s.H ⊆ spike s d w F := by
    intro z hz
    have inH : exp (z+log s.X) ∈ s.H.carrier := hz
    rw [exp_add,exp_log s.X_pos] at inH
    have h := high _ inH
    rw [mul_div_cancel_right₀ _ s.X_pos.ne'] at h
    exact ⟨(le_div_iff₀ s.X_pos).mpr (s.regH.subset inH).2,h⟩
  have a := measure_mono (μ := volume) sub
  rw [measure_preimage_add_right,volume_logs] at a
  exact a

#print axioms length_lower
#print axioms length_upper
#print axioms exponent_limit
#print axioms band_volume
end OrbArithmetic.Points
