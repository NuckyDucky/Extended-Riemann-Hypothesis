import OrbitDenseRates

/-!
# Costs of the second, deeper trim

Adapt the logarithmic estimates of OrbitDenseRates to joint contact
counting. With physical mass P and narrow mass m, the physical loss
budget only needs P³ ≤ m. Use the original narrow trim for the other core.
-/
namespace FieldTarget.OrbitTwoRates
open Real

structure Wide (q b m P L U n δ Δ ε : ℝ) : Prop where
  pos : 0 < Δ
  nodes : 9 * n * q < L
  order : δ < Δ
  small : 2 * Δ < log q / n / 2
  loss : n * (2 * Δ) ≤ 1 / P ^ 3
  errors : (2*Δ*(U*(9*n*q)*b^2)+1)*(log U/L) + U*(log U/L*(log q/n)) ≤ ε

theorem wide {q b m P L U n Δ ε : ℝ}
    (hq : 2 ≤ q) (hb : 1 < b) (hm : 0 < m)
    (hw : 4 * log q ≤ log b) (hbig : 10 ≤ log b)
    (hlo : 320*log b ≤ log m) (hhi : 1000 * log m ≤ b)
    (hp : 0 < P) (hP : 3*log P ≤ log m)
    (hL : L = (m^2*b^100)/b^2) (hU : U = m^2*b^100*b^2)
    (hn : n = m^2*b^60) (hd : Δ = 1/(m^3*b^120))
    (he : ε = 1/(m*b^25)) :
    Wide q b m P L U n (1/(m^32*b^66)) Δ ε := by
  have b0 := zero_lt_one.trans hb
  have q0 : 0 < q := by linarith
  have L0 : 0 < L := hL.symm ▸ by positivity
  have U0 : 0 < U := hU.symm ▸ by positivity
  have n0 : 0 < n := hn.symm ▸ by positivity
  have d0 : 0 < Δ := hd.symm ▸ by positivity
  have m1 : 1 ≤ log m := by linarith
  have m2 : 0 < log m := by linarith
  have B : 1/2 ≤ log q := by
    have hx := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num at hx
    exact le_trans (by linarith : (1:ℝ)/2 ≤ log 2) (log_le_log (by norm_num) hq)
  have B0 : 0 < log q := by linarith
  have blo : -1 ≤ log (log q) := by
    have v := one_sub_inv_le_log_of_pos B0
    have w : (log q)⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀ B0]; linarith
    linarith
  have bhi := log_le_self B0.le
  have b1 := log_pos hb
  have b2 := log_le_self b1.le
  have zl : log L = 2*log m + 98*log b := by
    rw [hL,log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_pow,log_pow,log_pow]
    push_cast
    ring
  have zu : log U = 2*log m + 102*log b := by
    rw [hU,log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_pow,log_pow,log_pow]
    push_cast
    ring
  have zn : log n = 2*log m + 60*log b := by
    rw [hn, log_mul (by positivity) (by positivity),log_pow,log_pow]
    push_cast
    ring
  have zd : log Δ = -(3*log m + 120*log b) := by
    rw [hd, one_div, log_inv, log_mul (by positivity) (by positivity), log_pow, log_pow]
    norm_num
  have Z : 0 < log U := by linarith
  have ε0 : 0 < ε := he.symm ▸ by positivity
  have upper := log_le_log Z (by linarith : log U ≤ b)
  have ze : log ε = -(log m + 25*log b) := by
    rw [he, one_div, log_inv, log_mul (by positivity) (by positivity), log_pow]
    norm_num
  have h2 := log_le_self (by norm_num : (0 : ℝ) ≤ 2)
  have h9 := log_le_self (by norm_num : (0 : ℝ) ≤ 9)
  have herr : (2*Δ*(U*(9*n*q)*b^2)+1)*(log U/L) + U*(log U/L*(log q/n)) ≤ ε := by
    refine (add_le_add ?_ ?_).trans_eq (add_halves ε)
    · rw [add_mul, one_mul]
      refine (add_le_add ?_ ?_).trans_eq (add_halves (ε / 2))
      all_goals
        rw [← log_le_log_iff (by positivity) (by positivity)]
        simp (disch := positivity) only [log_div,log_mul,log_pow]
        try push_cast
        linarith
    · rw [← log_le_log_iff (by positivity) (by positivity)]
      simp (disch := positivity) only [log_div,log_mul]
      linarith
  refine ⟨d0, ?_, ?_, ?_, ?_, herr⟩
  all_goals
    first
    | rw [← log_lt_log_iff (by positivity) (by positivity)]
    | rw [← log_le_log_iff (by positivity) (by positivity)]
  all_goals
    simp (disch := positivity) only [log_div,log_mul,log_pow,log_one]
    try push_cast
    linarith

end FieldTarget.OrbitTwoRates

#print axioms FieldTarget.OrbitTwoRates.wide
