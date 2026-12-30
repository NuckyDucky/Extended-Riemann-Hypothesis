import RayPast

/-! ## The omitted tail costs five inverse powers of the base -/
noncomputable section
namespace OrbArithmetic.Sharp
open Filter Real Finset MeasureTheory
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open scoped Classical Topology
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
set_option linter.concreteInstances false

open NumberField

variable {T h z u R A Z H : ℝ} {P N : ℕ}
variable {K : Type} [Field K] [NumberField K]

lemma parity_half (u : ℝ) : parity u * floorScale u ≤ exp (u / (-2)) := by
  refine (mul_le_mul_of_nonneg_right (parity_decay _) (scale_pos u).le).trans_eq ?_
  rw [floorScale,← exp_add];congr 1;ring

lemma half_integral (ht : 0 < T) (H : ℝ) :
    (∫ u in (reach T)..H, exp (u/(-2))) ≤ 2/T^5 := by
  have eq : exp (reach T / (-2)) = 1 / T^5 := by
    rw [reach,show 10*log T/(-2) = -((5:ℕ):ℝ)*log T by norm_num;ring,
      neg_mul,exp_neg,exp_natCast_mul,exp_log ht,one_div]
  rw [intervalIntegral.integral_comp_div exp (by norm_num : (-2:ℝ) ≠ 0),
    integral_exp,eq,smul_eq_mul]
  rw [show 2/T^5 = 2*(1/T^5) by ring]
  linarith only [(exp_pos (H / (-2))).le]

lemma tail_loss (P : ℕ) (ht : 1 ≤ T) :
    loss (P+3) T * (2/T^5) ≤ 2 * loss P T := by
  have t := zero_lt_one.trans_le ht
  have f := scale_pos T
  rw [loss,loss,pow_add]
  calc
    _ = 2 * (T^P/floorScale T) * (1/T^2) := by field_simp
    _ ≤ _ := mul_le_of_le_one_right (by positivity)
      (one_div_le_one_div_of_le (by norm_num) (one_le_pow₀ ht) |>.trans (by norm_num))

lemma reach_pos (s : Late h T) : 0 ≤ reach T := by unfold reach;linarith only [s.log1]

lemma mass_diff :
    (∫ u in (reach T)..H, parity u) = massK H - massK (reach T) := by
  exact eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals
    (parity_int 0 (reach T)) (parity_int _ _))

variable [IsGalois ℚ K]
lemma tail_bound (s : Late h T) (d : Width h R A N) (al : A ≤ log T)
    (hz : z ∈ Set.Icc (T-R) T) (hZ : 0 ≤ Z)
    (past : earlier K (P+3) h Z T) (top : reach T ≤ H) :
    (∫ u in (reach T)..H, spread (pooled K) A z u) ≤
      2*A*(massK H-massK (reach T)) + 2*tailRate K N R A * Z * loss P T := by
  let B := tailRate K N R A * Z
  have b : 0 ≤ B := mul_nonneg tailRate_nonneg hZ
  have e := (loss_pos (P+3) s.st).le
  have one (u : ℝ) (hu : u ∈ Set.Icc (reach T) H) :
      spread (pooled K) A z u ≤ 2*A*parity u + (B*loss (P+3) T)*exp (u/(-2)) := by
    rw [spread,mul_comm]
    refine (mul_le_mul_of_nonneg_right (high_tail s d al hz hu.1 hZ past)
      (parity_nonneg _)).trans ?_
    rw [add_mul,mul_assoc (tailRate K N R A * Z * loss (P+3) T),mul_comm (floorScale u)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (parity_half _) (mul_nonneg b e))
  have aux : IntervalIntegrable (fun u : ℝ => exp (u/(-2))) volume (reach T) H :=
    (by fun_prop : Continuous (fun u : ℝ => exp (u/(-2)))).intervalIntegrable _ _
  have i₁ := (parity_int (reach T) H).const_mul (2*A)
  have i₂ := aux.const_mul (B*loss (P+3) T)
  have cmp := intervalIntegral.integral_mono_on top (spread_int _ d.ap.le z _ _ top)
    (i₁.add i₂) one
  rw [intervalIntegral.integral_add i₁ i₂,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,mass_diff] at cmp
  refine cmp.trans (add_le_add le_rfl ?_)
  calc
    _ ≤ B*loss (P+3) T * (2/T^5) :=
      mul_le_mul_of_nonneg_left (half_integral s.st _) (mul_nonneg b e)
    _ = B*(loss (P+3) T * (2/T^5)) := mul_assoc .. 
    _ ≤ B*(2*loss P T) := mul_le_mul_of_nonneg_left (tail_loss P s.one) b
    _ = _ := by unfold B;ring

#print axioms parity_half
#print axioms half_integral
#print axioms tail_loss
#print axioms tail_bound
end OrbArithmetic.Sharp
