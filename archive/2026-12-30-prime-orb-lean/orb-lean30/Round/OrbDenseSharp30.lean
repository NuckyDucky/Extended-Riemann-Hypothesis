import OrbitDenseRates

/-!
# Numeric parameters at the lower endpoint of the prime band

I use m³ cells. The trim m⁻³² gives one contact. Taking the tilt
to be √(L log m) / log U gives a total price 2ε of order
√(log m) log U / √L. The construction works for real q > 1.
-/
namespace FieldTarget.OrbitDenseSharp
open Real Filter OrbitDenseRates
open private log_budget from OrbitRates

private theorem parameters {q b m L U n δ θ ε : ℝ}
    (hq : 1 < q) (hb : 1 < b) (hm : 0 < m)
    (hw : 4 * log q ≤ log b) (hbig : 10 ≤ log b)
    (hlo : 128 * log b ≤ log m) (hhi : log m ≤ b)
    (blo : -log b ≤ log (log q))
    (hL : L = m^2*b^100 / b^2) (hU : U = m^2*b^100*b^2)
    (hn : n = m^3) (hd : δ = 1/m^32)
    (ht : θ = m*b^49 * exp (log (log m)/2) / log U)
    (he : ε = 8*log m/θ) :
    Bounds q b m L U n δ θ ε ∧ contacts q b U n δ = 1 := by
  have b0 := zero_lt_one.trans hb
  have q0 := zero_lt_one.trans hq
  have L0 : 0 < L := hL.symm ▸ by positivity
  have U0 : 0 < U := hU.symm ▸ by positivity
  have n0 : 0 < n := hn.symm ▸ by positivity
  have d0 : 0 < δ := hd.symm ▸ by positivity
  have m1 : 1 ≤ log m := by linarith
  have m2 : 0 < log m := by linarith
  have B0 := log_pos hq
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
  have zn : log n = 3*log m := by rw [hn, log_pow]; norm_num
  have zd : log δ = -(32*log m) := by rw [hd, one_div, log_inv, log_pow]; norm_num
  have Z : 0 < log U := by linarith
  have θ0 : 0 < θ := ht.symm ▸ by positivity
  have ε0 : 0 < ε := he.symm ▸ by positivity
  have lower := log_nonneg (by linarith : 1 ≤ log U)
  have upper := log_le_log Z (by linarith : log U ≤ 3*b)
  rw [log_mul (by norm_num) b0.ne'] at upper
  have lowm := log_nonneg m1
  have upm := log_le_log m2 hhi
  have zt : log θ = log m + 49 * log b + log (log m)/2 - log (log U) := by
    rw [ht,log_div (by positivity) Z.ne', log_mul (by positivity) (by positivity),
      log_exp,log_mul hm.ne' (by positivity),log_pow]
    norm_num
  have ze : log ε = log 8 + log (log m) - log θ := by
    rw [he,log_div (by positivity) θ0.ne', log_mul (by positivity) m2.ne']
  have h2 := log_le_self (by norm_num : (0:ℝ) ≤ 2)
  have h3 := log_le_self (by norm_num : (0:ℝ) ≤ 3)
  have h8 := log_le_self (by norm_num : (0:ℝ) ≤ 8)
  have h8' := log_nonneg (by norm_num : (1:ℝ) ≤ 8)
  have h9 := log_le_self (by norm_num : (0:ℝ) ≤ 9)
  have gap : 2*δ < 1 / (U * (9*n*q)^2 * b^2) := by
    rw [← log_lt_log_iff (by positivity) (by positivity)]
    simp (disch := positivity) only [log_div,log_mul,log_pow,log_one]
    push_cast
    linarith
  have one : contacts q b U n δ = 1 := if_pos gap
  have henergy : θ^2/2*((2*(log q/n)*U + 1) * (2*(log U)^2/L)) ≤ 2*log m := by
    rw [add_mul,one_mul,mul_add,two_mul (log m)]
    refine add_le_add ?_ ?_
    all_goals
      rw [← log_le_log_iff (by positivity) (by positivity)]
      simp (disch := positivity) only [log_div,log_mul,log_pow,log_one]
      try push_cast
      linarith
  have hread : θ*ε = 8*log m := by rw [he]; field_simp
  have hcard : 2 * (n * (2*log b/log q) * U) + 1 ≤
      exp (θ*ε - θ^2/2*((2*(log q/n)*U + 1) * (2*(log U)^2/L))) := by
    rw [hread]
    refine (add_le_add ?_ ?_).trans_eq (add_halves _)
    all_goals
      rw [← log_le_log_iff (by positivity) (by positivity)]
      simp (disch := positivity) only [log_div,log_mul,log_exp,log_one]
      linarith
  have herr : contacts q b U n δ * (log U/L) + U * (log U/L * (log q / n)) ≤ ε := by
    rw [one,one_mul]
    refine (add_le_add ?_ ?_).trans_eq (add_halves _)
    all_goals
      rw [← log_le_log_iff (by positivity) (by positivity)]
      simp (disch := positivity) only [log_div,log_mul]
      linarith
  refine ⟨⟨hb,hm,L0,Z,n0,d0,θ0,?_,hw,hcard,herr,?_,?_,?_,?_,?_⟩,one⟩
  all_goals
    first
    | rw [← log_lt_log_iff (by positivity) (by positivity)]
    | rw [← log_le_log_iff (by positivity) (by positivity)]
  all_goals
    try simp (disch := positivity) only [log_div,log_mul,log_pow,log_one]
    try push_cast
    linarith

/-- No integrality condition on q or b is needed for the finite inequalities. -/
theorem of_size {q b : ℝ} {J : ℕ} (hq : 1 < q) (hJ : 128 ≤ J)
    (hb : 1 < b) (hw : 4 * log q ≤ log b) (hbig : 10 ≤ log b)
    (blo : -log b ≤ log (log q)) (hj : (2 * (J:ℝ))^2 ≤ b) :
    let m := b^J
    let X := m^2 * b^100
    let θ := m * b^49 * exp (log (log m)/2) / log (X*b^2)
    Bounds q b m (X/b^2) (X*b^2) (m^3) (1/m^32) θ (8*log m/θ) ∧
    contacts q b (X*b^2) (m^3) (1/m^32) = 1 := by
  have h : 128 ≤ (J:ℝ) := by exact_mod_cast hJ
  have b0 := zero_lt_one.trans hb
  refine parameters hq hb (by positivity) hw hbig ?_ ?_ blo rfl rfl rfl rfl rfl rfl
  · rw [log_pow]
    exact mul_le_mul_of_nonneg_right h (log_pos hb).le
  · rw [log_pow]
    exact log_budget (by linarith) hj

/-- Both copies of the rounding price fit the requested saving. -/
private theorem cost {b m U θ ξ : ℝ} {J : ℕ}
    (hJ : 128 ≤ J) (hb : 1 < b) (hξ : 0 < ξ)
    (hbig : 10 ≤ log b) (hj : (2 * (4 / ξ))^2 ≤ log b)
    (hfix : (10 + 2*log (2*(J:ℝ)+102))*2/ξ ≤ log b)
    (hm : m = b^J) (hu : U = m^2*b^100*b^2)
    (ht : θ = m * b^49 * exp (log (log m)/2) / log U) :
    2*(8*log m/θ) ≤ exp ((-(J:ℝ)-49+ξ)*log b) := by
  have b0 := zero_lt_one.trans hb
  have b1 := log_pos hb
  have m0 : 0 < m := hm.symm ▸ by positivity
  have h : 128 ≤ (J:ℝ) := by exact_mod_cast hJ
  have zm : log m = (J:ℝ)*log b := by rw [hm, log_pow]
  have hlo : 128*log b ≤ log m := by
    rw [zm]
    exact mul_le_mul_of_nonneg_right h b1.le
  have m1 : 1 ≤ log m := by linarith
  have m2 : 0 < log m := by linarith
  have zu : log U = 2*log m + 102*log b := by
    rw [hu,log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_pow,log_pow,log_pow]
    push_cast
    ring
  have Z : 0 < log U := by linarith
  have θ0 : 0 < θ := ht.symm ▸ by positivity
  have zt : log θ = log m + 49 * log b + log (log m)/2 - log (log U) := by
    rw [ht,log_div (by positivity) Z.ne',log_mul (by positivity) (by positivity),log_exp,
      log_mul m0.ne' (by positivity),log_pow]
    norm_num
  have zzu : log (log U) = log (2*(J:ℝ)+102) + log (log b) := by
    rw [show log U = (2*(J:ℝ)+102)*log b by rw [zu,zm]; ring,
        log_mul (by positivity) b1.ne']
  have hlog := log_budget (by positivity : 0 < 4 / ξ) hj
  rw [div_mul_eq_mul_div] at hlog
  have hlog' := (div_le_iff₀ hξ).mp hlog
  have hfix' := (div_le_iff₀ hξ).mp hfix
  have lowm := log_nonneg m1
  have highm := log_le_log m2 (by linarith : log m ≤ log U)
  have h2 := log_le_self (by norm_num : (0:ℝ) ≤ 2)
  have h8 := log_le_self (by norm_num : (0:ℝ) ≤ 8)
  rw [← log_le_log_iff (by positivity) (by positivity)]
  simp (disch := positivity) only [log_div,log_mul,log_exp]
  linarith

/-- The construction holds for every sufficiently large integer b.
No extra condition b^J = q^u is required. -/
theorem eventual {q ξ : ℝ} {J : ℕ} (hq : 1 < q) (hJ : 128 ≤ J) (hξ : 0 < ξ) :
    ∀ᶠ b : ℕ in atTop,
      let m := b^J
      let X := (m:ℝ)^2 * (b:ℝ)^100
      let θ := (m:ℝ) * b^49 * exp (log (log m)/2) / log (X*b^2)
      let ε := 8*log m/θ
      Bounds q b m (X/b^2) (X*b^2) ((m^3:ℕ):ℝ) (1/(m:ℝ)^32) θ ε ∧
      contacts q b (X*b^2) ((m^3:ℕ):ℝ) (1/(m:ℝ)^32) = 1 ∧
      0 < ε ∧ 2*ε ≤ exp ((-(J:ℝ)-49+ξ)*log b) := by
  have hcast : Tendsto (fun b : ℕ => (b:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog := Real.tendsto_log_atTop.comp hcast
  filter_upwards [hcast.eventually (eventually_gt_atTop 1),
    hlog.eventually (eventually_ge_atTop (4*log q)),
    hlog.eventually (eventually_ge_atTop 10),
    hlog.eventually (eventually_ge_atTop (-log (log q))),
    hcast.eventually (eventually_ge_atTop ((2*(J:ℝ))^2)),
    hlog.eventually (eventually_ge_atTop ((2*(4/ξ))^2)),
    hlog.eventually (eventually_ge_atTop ((10+2*log (2*(J:ℝ)+102))*2/ξ))]
    with b hb hw hbig hlo hj hvar hfix
  change 1 < (b:ℝ) at hb
  change -log (log q) ≤ log b at hlo
  have blo : -log b ≤ log (log q) := by linarith
  dsimp
  push_cast
  obtain ⟨h,one⟩ := of_size hq hJ hb hw hbig blo hj
  refine ⟨h,one,div_pos (mul_pos (by norm_num) ?_) h.angle,?_⟩
  · rw [log_pow]
    exact mul_pos (by exact_mod_cast (by omega : 0 < J)) (log_pos hb)
  · exact cost hJ hb hξ hbig hvar hfix rfl rfl rfl

/-- Parameters in the order required by the simultaneous capture lemma. -/
theorem exists_bounds {q ξ : ℝ} {J : ℕ} (hq : 1 < q) (hJ : 100000 ≤ J) (hξ : 0 < ξ) :
    ∀ᶠ b : ℕ in atTop,
      let m := b^J
      let X := (m:ℝ)^2 * (b:ℝ)^100
      ∃ (n : ℕ) (δ θ ε : ℝ),
        Bounds q b m (X/b^2) (X*b^2) n δ θ ε ∧
          ε ≤ exp ((-(J:ℝ)-49+ξ)*log b) := by
  filter_upwards [eventual hq (show 128 ≤ J from by omega) hξ] with b hb
  obtain ⟨h,_,hp,he⟩ := hb
  exact ⟨(b^J)^3,_,_,_,h,le_trans (by linarith only [hp]) he⟩

end FieldTarget.OrbitDenseSharp

#print axioms FieldTarget.OrbitDenseSharp.of_size
#print axioms FieldTarget.OrbitDenseSharp.eventual
#print axioms FieldTarget.OrbitDenseSharp.exists_bounds

