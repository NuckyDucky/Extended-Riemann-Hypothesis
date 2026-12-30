import RayMoments
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! ## One sign flip detects a large coordinate -/
noncomputable section
namespace OrbArithmetic.Sharp
open Filter Real Finset MeasureTheory

open scoped Classical Topology
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
set_option linter.concreteInstances false

open scoped ENNReal

variable {ι : Type} [Fintype ι]

lemma flip_large {a : ι → ℝ} {L : ℝ} {i : ι} (h : L < |a i|) (σ : ι → Bool) :
    L < |test a σ| ∨ L < |test a (revAt i σ)| := by
  by_contra! bad
  have b := abs_sub_le (test a σ) 0 (test a (revAt i σ))
  rw [sub_zero,zero_sub,abs_neg,test_rev,sub_sub_cancel,abs_mul,abs_mul,sgn_abs,
    abs_of_pos (show (0:ℝ)<2 by norm_num),mul_one] at b
  rw [test_rev] at bad
  linarith only [b,h,bad.1,bad.2]

theorem find_shift (a : ℝ → ι → ℝ) (L u v W : ℝ) (hw : 0 ≤ W) (len : 2*W < v-u)
    (S : (ι → Bool) → Set ℝ)
    (cost : ∀ σ, volume (S σ) ≤ ENNReal.ofReal W)
    (detect : ∀ z ∈ Set.Icc u v, ∀ σ, L < |test (a z) σ| → z ∈ S σ) :
    ∃ z ∈ Set.Icc u v, ∀ i, |a z i| ≤ L := by
  let N := Fintype.card (ι → Bool)
  let ticket (σ : ι → Bool) := (toMeasurable volume (S σ)).indicator (fun _ => (1:ℝ≥0∞))
  have meas (σ) : Measurable (ticket σ) :=
    measurable_const.indicator (measurableSet_toMeasurable ..)
  have cap (σ) : ∫⁻ z, ticket σ z ≤ ENNReal.ofReal W := by
    unfold ticket
    rw [lintegral_indicator_const (measurableSet_toMeasurable ..),one_mul,
      measure_toMeasurable]
    exact cost σ
  by_contra! bad
  have m : Measurable (fun z => ∑ σ, (ticket σ z + ticket σ z)) := by
    exact Finset.measurable_sum _ (fun σ _ => (meas σ).add (meas σ))
  have mk := mul_meas_ge_le_lintegral (μ := volume) m (N:ℝ≥0∞)
  rw [lintegral_finsetSum univ (f := fun σ z => ticket σ z + ticket σ z)
    (fun σ _ => (meas σ).add (meas σ))] at mk
  have ub : (N:ℝ≥0∞) * volume (Set.Icc u v) ≤ (N:ℝ≥0∞)*ENNReal.ofReal (W+W) := by
    refine le_trans ?_ (mk.trans ?_)
    · refine mul_le_mul' le_rfl (measure_mono ?_)
      intro z hz
      obtain ⟨i,hi⟩ := bad z hz
      have eq := Equiv.sum_comp (revAt i) (fun σ => ticket σ z)
      change (N:ℝ≥0∞) ≤ ∑ σ, (ticket σ z + ticket σ z)
      rw [sum_add_distrib]
      conv_rhs => rhs; rw [← eq]
      rw [← sum_add_distrib]
      have one : (N:ℝ≥0∞) = ∑ _σ : ι → Bool, (1:ℝ≥0∞) := by simp [N]
      rw [one]
      apply sum_le_sum
      intro σ _
      have ht (τ) (ht : L < |test (a z) τ|) : ticket τ z = 1 :=
        Set.indicator_of_mem (subset_toMeasurable volume (S τ) (detect z hz τ ht)) _
      rcases flip_large hi σ with h | h
      · rw [ht σ h]; exact le_self_add
      · rw [ht _ h]; exact le_add_self
    · rw [show (N:ℝ≥0∞)*ENNReal.ofReal (W+W) = ∑ _σ : ι → Bool, ENNReal.ofReal (W+W) by
        rw [sum_const,card_univ,nsmul_eq_mul]]
      apply sum_le_sum
      intro σ _
      rw [lintegral_add_left (meas σ),ENNReal.ofReal_add hw hw]
      exact add_le_add (cap σ) (cap σ)
  have hn : 0 < (N:ℝ) := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (ι → Bool))
  rw [Real.volume_Icc,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul hn.le,
    ← ENNReal.ofReal_mul hn.le,ENNReal.ofReal_le_ofReal_iff (by positivity)] at ub
  exact (by linarith only [len] : W+W < v-u).not_ge ((mul_le_mul_iff_right₀ hn).mp ub)

#print axioms flip_large
#print axioms find_shift
end OrbArithmetic.Sharp
