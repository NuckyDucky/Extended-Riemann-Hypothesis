import Batteries.Tactic.OpenPrivate
import OrbitRates

/-!
# Dense sampling on every growing cylinder

Write L and U for the ends of the prime window. At the original scale
X = m² b^100, use m² b^60 cells, tilt m b^26, and trim 1/(m^32 b^66).
One contact suffices when the global integer gap resolves the trim.
Otherwise the gap test itself bounds m and we charge every contact
using the separation of primes within a strip.
-/
namespace FieldTarget.OrbitDenseRates
open Real Filter

noncomputable def contacts (q b U n δ : ℝ) : ℝ :=
  if 2*δ < 1 / (U * (9*n*q)^2 * b^2) then 1
  else n * (2*log b/log q + 1) * (2*δ*U + 1)

set_option maxRecDepth 8192 in
structure Bounds (q b m L U n δ θ ε : ℝ) : Prop where
  b_gt : 1 < b
  m_pos : 0 < m
  l_pos : 0 < L
  z_pos : 0 < log U
  n_pos : 0 < n
  d_pos : 0 < δ
  angle : 0 < θ
  primes : q < L
  window : 4 * log q ≤ log b
  events : 2 * (n * (2*log b/log q) * U) + 1 ≤
    exp (θ*ε - θ^2/2*((2*(log q/n)*U + 1) * (2*(log U)^2/L)))
  errors : contacts q b U n δ * (log U/L) + U * (log U/L * (log q / n)) ≤ ε
  slack : 2*ε ≤ b/m
  count : n ≤ m ^ 100
  small : 2 * δ < log q / n / 2
  buffer : 1 / m ^ 100 < δ * (1 / b)
  loss : n * (2 * δ) ≤ 1 / m ^ 3

open private log_budget from OrbitRates

private theorem parameters {q b m L U n δ θ ε : ℝ}
    (hq : 2 ≤ q) (hb : 1 < b) (hm : 0 < m)
    (hw : 4 * log q ≤ log b) (hbig : 10 ≤ log b)
    (hlo : log b ≤ log m) (hhi : 1000 * log m ≤ b)
    (hL : L = (m^2*b^100)/b^2) (hU : U = m^2*b^100*b^2)
    (hn : n = m^2*b^60) (hd : δ = 1/(m^32*b^66))
    (ht : θ = m*b^26) (he : ε = 1/(m*b^25)) :
    Bounds q b m L U n δ θ ε := by
  have b0 := zero_lt_one.trans hb
  have q0 : 0 < q := by linarith
  have L0 : 0 < L := hL.symm ▸ by positivity
  have U0 : 0 < U := hU.symm ▸ by positivity
  have n0 : 0 < n := hn.symm ▸ by positivity
  have d0 : 0 < δ := hd.symm ▸ by positivity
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
  have zd : log δ = -(32*log m + 66*log b) := by
    rw [hd, one_div, log_inv, log_mul (by positivity) (by positivity), log_pow, log_pow]
    norm_num
  have Z : 0 < log U := by linarith
  have θ0 : 0 < θ := ht.symm ▸ by positivity
  have ε0 : 0 < ε := he.symm ▸ by positivity
  have upper := log_le_log Z (by linarith : log U ≤ b)
  have zt : log θ = log m + 26 * log b := by
    rw [ht,log_mul hm.ne' (by positivity),log_pow]
    norm_num
  have ze : log ε = -(log m + 25 * log b) := by
    rw [he, one_div, log_inv, log_mul hm.ne' (by positivity), log_pow]
    norm_num
  have h2 := log_le_self (by norm_num : (0:ℝ) ≤ 2)
  have h5 := log_le_self (by norm_num : (0:ℝ) ≤ 5)
  have h9 := log_le_self (by norm_num : (0:ℝ) ≤ 9)
  have henergy : θ^2/2*((2*(log q/n)*U + 1) * (2*(log U)^2/L)) ≤ 1 := by
    rw [add_mul,one_mul,mul_add]
    refine (add_le_add ?_ ?_).trans_eq (add_halves _)
    all_goals
      rw [← log_le_log_iff (by positivity) (by positivity)]
      simp (disch := positivity) only [log_div, log_mul, log_pow, log_one]
      try push_cast
      linarith
  have hread : θ*ε = b := by rw [ht,he]; field_simp
  have hcard : 2 * (n * (2*log b/log q) * U) + 1 ≤
      exp (θ*ε - θ^2/2*((2*(log q/n)*U + 1) * (2*(log U)^2/L))) := by
    rw [hread]
    refine (add_le_add ?_ ?_).trans_eq (add_halves _)
    all_goals
      rw [← log_le_log_iff (by positivity) (by positivity)]
      simp (disch := positivity) only [log_div, log_mul, log_exp, log_one]
      linarith
  have herr : contacts q b U n δ * (log U/L) + U * (log U/L * (log q / n)) ≤ ε := by
    refine (add_le_add ?_ ?_).trans_eq (add_halves _)
    · unfold contacts
      split
      · rw [one_mul, ← log_le_log_iff (by positivity) (by positivity)]
        simp (disch := positivity) only [log_div]
        linarith
      · rename_i hmild
        have hrev := not_lt.mp hmild
        rw [← log_le_log_iff (by positivity) (by positivity)] at hrev
        simp (disch := positivity) only [log_div, log_mul, log_pow, log_one] at hrev
        push_cast at hrev
        have hm7 : log m ≤ 7 * log b := by linarith
        have hbound : 2*log b/log q + 1 ≤ 5*b := by
          have hh := log_le_self b0.le
          have hdiv := (div_le_iff₀ B0).mpr
            (show 2*log b ≤ 4*b*log q from by nlinarith)
          linarith
        have hK := log_le_log (by positivity) hbound
        rw [log_mul (by norm_num) b0.ne'] at hK
        rw [mul_add, mul_one,add_mul]
        refine (add_le_add ?_ ?_).trans_eq (add_halves _)
        all_goals
          rw [← log_le_log_iff (by positivity) (by positivity)]
          simp (disch := positivity) only [log_div,log_mul]
          linarith
    · rw [← log_le_log_iff (by positivity) (by positivity)]
      simp (disch := positivity) only [log_div,log_mul]
      linarith
  refine ⟨hb,hm,L0,Z,n0,d0,θ0,?_,hw,hcard,herr,?_,?_,?_,?_,?_⟩
  all_goals
    first
    | rw [← log_lt_log_iff (by positivity) (by positivity)]
    | rw [← log_le_log_iff (by positivity) (by positivity)]
  all_goals
    try simp (disch := positivity) only [log_div,log_mul,log_pow,log_one]
    try push_cast
    linarith

theorem of_size {q b : ℝ} {J : ℕ} (hq : 2 ≤ q) (hJ : 1 ≤ J)
    (hb : 1 < b) (hw : 4 * log q ≤ log b) (hbig : 10 ≤ log b)
    (hj : (2 * (1000 * (J:ℝ)))^2 ≤ b) :
    let m := b^J
    let X := m^2 * b^100
    let θ := m * b^26
    Bounds q b m (X/b^2) (X*b^2) (m^2*b^60) (1/(m^32*b^66)) θ (1/(m*b^25)) := by
  have h : 1 ≤ (J:ℝ) := by exact_mod_cast hJ
  have b0 := zero_lt_one.trans hb
  refine parameters hq hb (by positivity) hw hbig ?_ ?_ rfl rfl rfl rfl rfl rfl
  · rw [log_pow]
    simpa using mul_le_mul_of_nonneg_right h (log_pos hb).le
  · rw [log_pow, ← mul_assoc]
    exact log_budget (by linarith) hj

theorem eventual {q : ℝ} {J : ℕ} (hq : 2 ≤ q) (hJ : 1 ≤ J) :
    ∀ᶠ b : ℕ in atTop,
      let m := b^J
      let X := (m:ℝ)^2 * (b:ℝ)^100
      let θ := (m:ℝ) * b^26
      Bounds q b m (X/b^2) (X*b^2) (((m^2*b^60 : ℕ)):ℝ) (1/((m:ℝ)^32*b^66)) θ (1/((m:ℝ)*b^25)) := by
  have hcast : Tendsto (fun b : ℕ => (b:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog := Real.tendsto_log_atTop.comp hcast
  filter_upwards [hcast.eventually (eventually_gt_atTop 1),
    hlog.eventually (eventually_ge_atTop (4*log q)), hlog.eventually (eventually_ge_atTop 10),
    hcast.eventually (eventually_ge_atTop ((2*(1000*(J:ℝ)))^2))] with b hb hw hbig hj
  dsimp
  push_cast
  exact of_size hq hJ hb hw hbig hj

end FieldTarget.OrbitDenseRates

#print axioms FieldTarget.OrbitDenseRates.of_size
#print axioms FieldTarget.OrbitDenseRates.eventual
