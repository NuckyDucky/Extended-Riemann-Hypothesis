import OrbitDenseRates

/-!
# Trim for ordinary integer nodes

Keep the dense event count, tilt and price. Only the geometric inequalities
need a new estimate. Each prime exceeds every node. A single exceptional
sample therefore fits in the previous boundary budget.
-/
namespace FieldTarget.OrbitThirdRates
open Real

structure Trim (q b m L U n δ : ℝ) : Prop where
  pos : 0 < δ
  nodes : 9 * n * q < L
  gap : 2 * δ < 1 / (U * (9 * n * q) * b ^ 2)
  small : 2 * δ < log q / n / 2
  loss : n * (2 * δ) ≤ 1 / m ^ 3

theorem trim {q b m : ℝ} (hq : 2 ≤ q) (hb : 1 < b) (hm : 0 < m)
    (hw : 4 * log q ≤ log b) (hbig : 10 ≤ log b) (hlo : 320 * log b ≤ log m) :
    Trim q b m (m^2*b^100/b^2) (m^2*b^100*b^2) (m^2*b^60) (1/(m^5*b^120)) := by
  have b0 := zero_lt_one.trans hb
  have q0 : 0 < q := by linarith
  have h2 := log_le_self (by norm_num : (0 : ℝ) ≤ 2)
  have h9 := log_le_self (by norm_num : (0 : ℝ) ≤ 9)
  have B : 1/2 ≤ log q := by
    have hx := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num at hx
    exact le_trans (by linarith : (1:ℝ)/2 ≤ log 2) (log_le_log (by norm_num) hq)
  have B0 : 0 < log q := by linarith
  have blo : -1 ≤ log (log q) := by
    have v := one_sub_inv_le_log_of_pos B0
    have w : (log q)⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀ B0]; linarith
    linarith
  refine ⟨by positivity, ?_, ?_, ?_, ?_⟩
  all_goals
    first
    | rw [← log_lt_log_iff (by positivity) (by positivity)]
    | rw [← log_le_log_iff (by positivity) (by positivity)]
  all_goals
    simp (disch := positivity) only [log_div,log_mul,log_pow,log_one]
    try push_cast
    linarith

theorem single {q b m L U n δ θ ε : ℝ}
    (h : OrbitDenseRates.Bounds q b m L U n δ θ ε) (hq : 1 < q) (hn : 1 ≤ n) (hU : 0 < U) :
    log U/L + U * (log U/L * (log q / n)) ≤ ε := by
  have hb := log_pos h.b_gt
  have hq' := log_pos hq
  have hd := h.d_pos
  have hc : 1 ≤ OrbitDenseRates.contacts q b U n δ := by
    unfold OrbitDenseRates.contacts
    split
    · exact le_rfl
    · exact one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le hn (le_add_of_nonneg_left (by positivity)))
        (le_add_of_nonneg_left (by positivity))
  exact (add_le_add (le_mul_of_one_le_left (div_nonneg h.z_pos.le h.l_pos.le) hc) le_rfl).trans h.errors

end FieldTarget.OrbitThirdRates

#print axioms FieldTarget.OrbitThirdRates.trim
#print axioms FieldTarget.OrbitThirdRates.single
