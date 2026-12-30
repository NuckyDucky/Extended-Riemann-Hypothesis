import RayKernel

/-! ## Finite kernel mass bounds without an improper integral -/
noncomputable section
namespace OrbArithmetic.Sharp
open Filter Real Finset MeasureTheory
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open scoped Classical Topology
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
set_option linter.concreteInstances false

lemma log_two : 1/2 ≤ Real.log 2 ∧ Real.log 2 ≤ 1 :=
  ⟨by linarith only [Real.log_two_gt_d9],by linarith only [Real.log_two_lt_d9]⟩

lemma parity_first {u : ℝ} (a : 0 < u) (b : u < log 2) :
    1/2 ≤ parity u := by
  have lo := one_le_exp a.le
  have hi : exp u < 2 := (lt_log_iff_exp_lt (by norm_num)).mp b
  have eq : ⌊exp u⌋₊ = 1 := (Nat.floor_eq_iff (by positivity)).mpr (by rw [Nat.cast_one,one_add_one_eq_two]; exact ⟨lo,hi⟩)
  rw [parity,eq,le_div_iff₀ (exp_pos _)]
  norm_num
  linarith only [hi]

lemma mass_upper (L : ℝ) : massK L ≤ log 2 := by
  have hp : 0 < log 2 := log_pos (by norm_num)
  have ht : IntervalIntegrable (fun u => trunc (u-log 2)) volume 0 L := by
    simpa using (trunc_int (0-log 2) (L-log 2)).comp_sub_right (log 2)
  have z : (∫ u in (0-log 2)..0, trunc u) = 0 := by
    have low : 0-log 2 ≤ 0 := by linarith
    have eq : (∫ u in (0-log 2)..0, trunc u) = ∫ _ in (0-log 2)..0, (0:ℝ) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [Measure.ae_ne (volume : Measure ℝ) 0] with u ne hu
      rw [Set.uIoc_of_le low] at hu
      exact trunc_neg (lt_of_le_of_ne hu.2 ne)
    simpa using eq
  have le : (∫ u in (L-log 2)..L, trunc u) ≤ log 2 := by
    have e := intervalIntegral.integral_mono_on (show L-log 2 ≤ L by linarith)
      (trunc_int _ _) (intervalIntegrable_const (c := (1:ℝ))) (fun u _ => (trunc_range u).2)
    simpa using e
  rw [massK,funext parity_identity,intervalIntegral.integral_sub (trunc_int ..) ht,
    intervalIntegral.integral_comp_sub_right]
  have e := intervalIntegral.integral_add_adjacent_intervals
    (trunc_int (0-log 2) 0) (trunc_int 0 (L-log 2))
  have f := intervalIntegral.integral_add_adjacent_intervals
    (trunc_int 0 (L-log 2)) (trunc_int (L-log 2) L)
  linarith only [z,e,f,le]

lemma mass_lower {L : ℝ} (hL : log 2 ≤ L) : 1/4 ≤ massK L := by
  have hp : 0 < log 2 := log_pos (by norm_num)
  refine le_trans ?_ (intervalIntegral.integral_mono_interval (le_refl (0:ℝ)) hp.le hL
    (Eventually.of_forall (fun u => parity_nonneg u)) (parity_int 0 L))
  have e := intervalIntegral.integral_mono_on_of_le_Ioo hp.le
    (intervalIntegrable_const (c := (1:ℝ)/2)) (parity_int 0 (log 2))
    (fun _ h => parity_first h.1 h.2)
  rw [intervalIntegral.integral_const,smul_eq_mul] at e
  linarith only [log_two.1,e]

#print axioms mass_lower
#print axioms mass_upper
end OrbArithmetic.Sharp
