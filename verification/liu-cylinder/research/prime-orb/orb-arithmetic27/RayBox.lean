import RaySignal
import RayKernel

/-! ## Integrating a parity window while retaining the sharp prime cut -/
noncomputable section
namespace OrbArithmetic.Sharp
open Filter Real Finset MeasureTheory
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open scoped Classical Topology
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
set_option linter.concreteInstances false

lemma times_box (f : ℝ → ℝ) (a b : ℝ) :
    (fun u => f u * box a b u) = (Set.Ico a b).indicator f := by
  funext u
  by_cases h : a ≤ u ∧ u < b
  · rw [box,ite_eq_left h,mul_one,Set.indicator_of_mem (show u ∈ Set.Ico a b from h)]
  · rw [box,ite_eq_right h,mul_zero,Set.indicator_of_notMem (show u ∉ Set.Ico a b from h)]

lemma box_meas (a b : ℝ) : Measurable (box a b) := by
  simpa only [← times_box,one_mul] using
    (measurable_const (a := (1:ℝ))).indicator (measurableSet_Ico (a := a) (b := b))

lemma box_int (a b x y : ℝ) : IntervalIntegrable (box a b) volume x y :=
  bounded_int (box_meas a b) (box_abs a b) x y

lemma parity_box_int (a b x y : ℝ) :
    IntervalIntegrable (fun u => parity u * box a b u) volume x y := by
  apply bounded_int (M := 1) (parity_meas.mul (box_meas a b))
  intro u
  rw [Pi.mul_apply,abs_mul,abs_of_nonneg (parity_nonneg _)]
  exact (mul_le_of_le_one_right (parity_nonneg _) (box_abs ..)).trans (parity_le _)

lemma box_add (v a b u : ℝ) : box a b (v+u) = box (a-v) (b-v) u := by
  simp only [box,sub_le_iff_le_add,lt_sub_iff_add_lt,add_comm v u]

lemma parity_box_add_int (v a b x y : ℝ) :
    IntervalIntegrable (fun u => parity u * box a b (v+u)) volume x y := by
  simp_rw [box_add]
  exact parity_box_int .. 

lemma box_cost {L a b : ℝ} (hL : 0 ≤ L) (ab : a ≤ b) :
    (∫ u in (0:ℝ)..L, box a b u) ≤ b-a := by
  have eq : box a b = (Set.Ico a b).indicator (fun _ => (1:ℝ)) := by
    simpa only [one_mul] using times_box (fun _ => (1:ℝ)) a b
  rw [eq,intervalIntegral.integral_of_le hL,setIntegral_indicator measurableSet_Ico,
    setIntegral_const,smul_eq_mul,mul_one,← Real.volume_real_Ico_of_le ab]
  exact measureReal_mono Set.inter_subset_right

lemma full_box {H a b : ℝ} (hH : 0 ≤ H) (ab : a ≤ b) (top : b ≤ H) :
    (∫ u in (0:ℝ)..H, parity u * box a b u) = ∫ u in a..b, parity u := by
  rw [times_box,intervalIntegral.integral_of_le hH,intervalIntegral.integral_of_le ab,
    ← integral_Ico_eq_integral_Ioc,← integral_Ico_eq_integral_Ioc,
    setIntegral_indicator measurableSet_Ico,Set.inter_comm,← setIntegral_indicator measurableSet_Ico]
  refine setIntegral_congr_fun measurableSet_Ico (fun u hu => ?_)
  by_cases h : 0 ≤ u
  · exact Set.indicator_of_mem (show u ∈ Set.Ico 0 H from ⟨h,hu.2.trans_le top⟩) _
  · rw [Set.indicator_of_notMem (show u ∉ Set.Ico 0 H from fun m => h m.1),parity_neg (lt_of_not_ge h)]

#print axioms box_int
#print axioms parity_box_add_int
#print axioms box_cost
#print axioms full_box
end OrbArithmetic.Sharp
