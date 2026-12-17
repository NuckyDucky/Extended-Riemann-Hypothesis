import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite parameters for the square cylinder

At the scale X = m² b^100 of OpenAI math, Primes.Scale, use U b cells
and trim m^(-7). L and U are the ends of the prime window. The tilt is
sqrt(L) / log U and the independent score and geometric allowances
are both 6 log(m) / tilt. There is no dependence on a shift net.
-/
namespace FieldTarget.OrbitRates

set_option maxRecDepth 8192
open Real Filter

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
  width : 2 * (log q / n) < 1 / U
  gap : 2*δ < 1 / (U * (9*n*q)^2 * b^2)
  events : 2 * (n * (2*log b/log q) * U) + 1 ≤ exp (θ*ε - θ^2/2*(2*(log U)^2/L))
  errors : log U/L + U * (log U/L * (log q / n)) ≤ ε
  saving : 2*ε ≤ 36/(m*b^47)
  slack : 36/(m*b^47) ≤ b/m
  count : n ≤ m ^ 100
  small : 2 * δ < log q / n / 2
  buffer : 1 / m ^ 100 < δ * (1 / b)
  loss : n * (2 * δ) ≤ 1 / m ^ 3

private theorem log_budget {b j : ℝ} (hj : 0 < j) (hb : (2*j)^2 ≤ b) :
    j * log b ≤ b := by
  have h : 0 < b := lt_of_lt_of_le (by positivity) hb
  have h₁ := log_le_self (by positivity : 0 ≤ b/(2*j))
  rw [log_div h.ne' (by positivity)] at h₁
  have h₂ := log_le_self (by positivity : 0 ≤ 2*j)
  have h₃ := (le_div_iff₀ (by positivity : 0 < 2*j)).mpr
    (by nlinarith : 2*j*(2*j) ≤ b)
  rw [mul_comm, ← le_div_iff₀ hj]
  rw [show b/j = 2*(b/(2*j)) by ring]
  linarith

private theorem parameters {q b m L U n δ θ ε : ℝ}
    (hq : 2 ≤ q) (hb : 1 < b) (hm : 0 < m)
    (hw : 4 * log q ≤ log b) (hbig : 10 ≤ log b)
    (hlo : 320 * log b ≤ log m) (hhi : log m ≤ b)
    (hL : L = (m^2*b^100)/b^2) (hU : U = m^2*b^100*b^2)
    (hn : n = m^2*b^103) (hd : δ = 1/m^7)
    (ht : θ = m*b^49/log U) (he : ε = 6*log m/θ) :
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
  have zn : log n = 2*log m + 103*log b := by
    rw [hn, log_mul (by positivity) (by positivity),log_pow,log_pow]
    push_cast
    ring
  have zd : log δ = -(7*log m) := by rw [hd, one_div, log_inv, log_pow]; norm_num
  have Z : 0 < log U := by linarith
  have θ0 : 0 < θ := ht.symm ▸ by positivity
  have ε0 : 0 < ε := he.symm ▸ by positivity
  have lower := log_nonneg (by linarith : 1 ≤ log U)
  have upper := log_le_log Z (by linarith : log U ≤ 3*b)
  rw [log_mul (by norm_num) b0.ne'] at upper
  have lowm := log_nonneg m1
  have upm := log_le_log m2 hhi
  have zt : log θ = log m + 49 * log b - log (log U) := by
    rw [ht,log_div (by positivity) Z.ne',log_mul hm.ne' (by positivity),log_pow]; norm_num
  have ze : log ε = log 6 + log (log m) - log θ := by
    rw [he,log_div (by positivity) θ0.ne', log_mul (by positivity) m2.ne']
  have h2 := log_le_self (by norm_num : (0:ℝ) ≤ 2)
  have h3 := log_le_self (by norm_num : (0:ℝ) ≤ 3)
  have h6 := log_le_self (by norm_num : (0:ℝ) ≤ 6)
  have h6' := log_nonneg (by norm_num : (1:ℝ) ≤ 6)
  have h9 := log_le_self (by norm_num : (0:ℝ) ≤ 9)
  have henergy : θ^2/2*(2*(log U)^2/L) = 1 := by
    rw [ht,hL]
    field_simp
  have hread : θ*ε = 6*log m := by rw [he]; field_simp
  have hcard : 2 * (n * (2*log b/log q) * U) + 1 ≤ exp (θ*ε - θ^2/2*(2*(log U)^2/L)) := by
    rw [henergy,hread]
    refine (add_le_add ?_ ?_).trans_eq (add_halves _)
    all_goals
      rw [← log_le_log_iff (by positivity) (by positivity)]
      simp (disch := positivity) only [log_div, log_mul,
        log_exp,log_one]
      linarith
  have herr : log U/L + U * (log U/L * (log q / n)) ≤ ε := by
    refine (add_le_add ?_ ?_).trans_eq (add_halves _)
    all_goals
      rw [← log_le_log_iff (by positivity) (by positivity)]
      simp (disch := positivity) only [log_div,log_mul]
      linarith
  have h36 : log 36 = log 2 + log 6 + log 3 := by
    rw [← log_mul (by norm_num) (by norm_num), ← log_mul (by norm_num) (by norm_num)]
    norm_num
  refine ⟨hb,hm,L0,Z,n0,d0,θ0,?_,hw,?_,?_,hcard,herr,?_,?_,?_,?_,?_,?_⟩
  all_goals
    first
    | rw [← log_lt_log_iff (by positivity) (by positivity)]
    | rw [← log_le_log_iff (by positivity) (by positivity)]
  all_goals
    try simp (disch := positivity) only [log_div,log_mul,log_pow,log_one]
    try push_cast
    linarith

/-- All thresholds are finite. In particular, the estimates already work
for the entire range J ≥ 320. -/
theorem of_size {q b : ℝ} {J : ℕ} (hq : 2 ≤ q) (hJ : 320 ≤ J)
    (hb : 1 < b) (hw : 4 * log q ≤ log b) (hbig : 10 ≤ log b)
    (hj : (2 * (J:ℝ))^2 ≤ b) :
    let m := b^J
    let X := m^2 * b^100
    let θ := m * b^49 / log (X*b^2)
    Bounds q b m (X/b^2) (X*b^2) (m^2*b^103) (1/m^7) θ (6*log m/θ) := by
  have h : 320 ≤ (J:ℝ) := by exact_mod_cast hJ
  have b0 := zero_lt_one.trans hb
  refine parameters hq hb (by positivity) hw hbig ?_ ?_ rfl rfl rfl rfl rfl rfl
  · rw [log_pow]
    exact mul_le_mul_of_nonneg_right h (log_pos hb).le
  · rw [log_pow]
    exact log_budget (by linarith) hj

theorem eventual {q : ℝ} {J : ℕ} (hq : 2 ≤ q) (hJ : 320 ≤ J) :
    ∀ᶠ b : ℕ in atTop,
      let m := b^J
      let X := (m:ℝ)^2 * (b:ℝ)^100
      let θ := (m:ℝ) * b^49 / log (X*b^2)
      Bounds q b m (X/b^2) (X*b^2) (((m^2*b^103 : ℕ)):ℝ) (1/(m:ℝ)^7) θ (6*log m/θ) := by
  have hcast : Tendsto (fun b : ℕ => (b:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog := Real.tendsto_log_atTop.comp hcast
  filter_upwards [hcast.eventually (eventually_gt_atTop 1),
    hlog.eventually (eventually_ge_atTop (4*log q)), hlog.eventually (eventually_ge_atTop 10),
    hcast.eventually (eventually_ge_atTop ((2*(J:ℝ))^2))] with b hb hw hbig hj
  dsimp
  push_cast
  exact of_size hq hJ hb hw hbig hj

end FieldTarget.OrbitRates

#print axioms FieldTarget.OrbitRates.of_size
#print axioms FieldTarget.OrbitRates.eventual
