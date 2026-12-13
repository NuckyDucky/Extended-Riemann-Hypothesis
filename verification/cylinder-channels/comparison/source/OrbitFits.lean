import OrbitCapacity
import OrbitSurplus
import OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.Estimates
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Basic

/-!
# Uniform credit for the digit accumulator

The digit widths, credit and Fits interface are from OpenAI math,
DigitSum/Estimates, revision 0a7d702ba75db81ba09de7600adeefcd637588c1,
Apache-2.0. We use the dilation capacity instead of fixing the exponent.
One lower bound on regularity permits one cutoff across all exponents.
-/
namespace FieldTarget.OrbitFits
open Real Filter NumberField
open scoped Topology
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum

/-- The same one-variable estimate controls the low and high regions. -/
theorem polylog (a : ℝ) (D : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, a * (log x)^D ≤ ε*x := by
  have ht : Tendsto (fun y : ℝ => a * (y^D * exp (-y))) atTop (𝓝 0) := by
    simpa using (tendsto_pow_mul_exp_neg_atTop_nhds_zero D).const_mul a
  filter_upwards [eventually_gt_atTop 0,
    (ht.comp tendsto_log_atTop).eventually (ge_mem_nhds he)] with x hx h
  change a * ((log x)^D * exp (-log x)) ≤ ε at h
  rwa [exp_neg,exp_log hx,← mul_assoc,← div_eq_mul_inv,div_le_iff₀ hx] at h

private theorem root_add {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    √(x+y) ≤ √x + √y := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  rw [add_sq,Real.sq_sqrt hx,Real.sq_sqrt hy]
  linarith only [show 0 ≤ 2 * √x * √y by positivity]

/-- The depth charge is sublinear even relative to fourth roots.
The estimate is uniform over every remaining depth k ≥ 1. -/
theorem high (D : ℕ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ m : ℕ in atTop, ∀ k : ℝ, 1 ≤ k →
      (log ((k + log m)^20))^D + log (k^2) ≤ a*k + slack m := by
  let e := min a 1
  have he : 0 < e := lt_min ha one_pos
  have ev : ∀ᶠ x : ℝ in atTop, (20*log x)^D + 2*log x ≤ e * √(√x) := by
    have ht := tendsto_sqrt_atTop.comp tendsto_sqrt_atTop
    filter_upwards [eventually_gt_atTop 0,
      ht.eventually (polylog (80^D) D (half_pos he)),
      ht.eventually (polylog 8 1 (half_pos he))] with x hx hD h1
    change (80:ℝ)^D * (log (√(√x)))^D ≤ e/2 * √(√x) at hD
    change 8 * (log (√(√x)))^1 ≤ e/2 * √(√x) at h1
    rw [← mul_pow,log_sqrt (by positivity),log_sqrt hx.le,
      show 80*(log x/2/2) = 20*log x by ring] at hD
    rw [pow_one,log_sqrt (by positivity),log_sqrt hx.le] at h1
    linarith only [hD,h1]
  obtain ⟨X,hX⟩ := eventually_atTop.mp ev
  filter_upwards [(tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (max 0 X))] with m hm k hk
  obtain ⟨hm0,hmX⟩ := max_le_iff.mp (show max 0 X ≤ log m from hm)
  have hk0 := zero_lt_one.trans_le hk
  have h := hX (k+log m) (hmX.trans (le_add_of_nonneg_left hk0.le))
  have hs : √(√(k+log m)) ≤ k + √(√(log m)) := by
    refine (sqrt_le_sqrt (root_add hk0.le hm0)).trans
      ((root_add (sqrt_nonneg _) (sqrt_nonneg _)).trans (add_le_add_left ?_ _))
    exact (sqrt_le_sqrt (sqrt_le_self_iff.mpr (Or.inr hk))).trans
      (sqrt_le_self_iff.mpr (Or.inr hk))
  rw [log_pow,log_pow]
  push_cast
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (log_le_log hk0 (le_add_of_nonneg_right hm0)) (by norm_num : (0:ℝ) ≤ 2))).trans
    (h.trans ((mul_le_mul_of_nonneg_left hs he.le).trans ?_))
  rw [mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) hk0.le)
    (mul_le_of_le_one_left (by positivity) (min_le_right _ _))

/-- The exact reciprocal credit increment between consecutive digits. -/
theorem increment {j N : ℕ} (h : j < N) :
    let k := (N:ℝ)-j
    credit N (j+1) - credit N j = 2/(k*(k+1)) := by
  have hk : 0 < (N:ℝ) - j := sub_pos.mpr (by exact_mod_cast h)
  dsimp only [credit]
  rw [Nat.cast_add,Nat.cast_one,← sub_sub,sub_add_cancel]
  field_simp
  ring

theorem advance {j N : ℕ} (hj : j < N) {w z : ℝ}
    (hz : z + log (((N:ℝ)-j)^2) ≤ w) :
    exp (w + credit N j) + exp z ≤ exp (w + credit N (j+1)) := by
  let k := (N:ℝ)-j
  have hk : 1 ≤ k := by
    unfold k
    rw [le_sub_iff_add_le,add_comm]
    exact_mod_cast hj
  have hk0 := zero_lt_one.trans_le hk
  have h₁ : exp z ≤ exp w * (1/k^2) := by
    rw [mul_one_div,le_div_iff₀ (by positivity)]
    exact (show exp z * k^2 = exp (z + log (k^2)) by
      rw [exp_add,exp_log (by positivity)]).le.trans (exp_le_exp.mpr hz)
  have h₂ : 1/k^2 ≤ credit N (j+1) - credit N j := by
    rw [increment hj]
    change 1/k^2 ≤ 2/(k*(k+1))
    field_simp
    linarith only [hk]
  let x := w + credit N j
  have h₃ := exp_le_exp.mpr (le_add_of_nonneg_right (credit_nonneg hj.le) : w ≤ x)
  have h₄ := h₁.trans (mul_le_mul h₃ h₂ (by positivity) (exp_pos _).le)
  refine (add_le_add le_rfl h₄).trans ?_
  change exp x + exp x * _ ≤ _
  rw [← mul_one_add]
  refine (mul_le_mul_of_nonneg_left
    (show 1 + (credit N (j+1) - credit N j) ≤ exp (credit N (j+1) - credit N j) by
      rw [add_comm]; exact Real.add_one_le_exp _) (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  unfold x
  linarith

variable {K : Type} [Field K] [NumberField K] {P : ScaleParams}

theorem log_scale {q : ℕ} (s : Scale q P) {c₀ : ℝ} (hc₀ : 0 < c₀) (hp : c₀ ≤ P.c) :
    log s.m ≤ 2 / c₀^2 * log s.b := by
  rw [s.m_eq,Nat.cast_pow,log_pow]
  have hh : RegularH s.b (s.b^P.J) P.c s.H := s.m_eq ▸ s.regH
  have hJ := OrbitCapacity.packing s.b_ge P.c_pos hh
  have hJ' : (P.J:ℝ) ≤ 2 / c₀^2 := by
    rw [le_div_iff₀' (by positivity)]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc₀.le hp 2)
      (Nat.cast_nonneg _)).trans hJ
  exact mul_le_mul_of_nonneg_right hJ' (log_nonneg (by exact_mod_cast s.b_pos))

private theorem low (Q : DigitPrime K) (D : ℕ) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∀ᶠ B : ℕ in atTop, ∀ {P : ScaleParams} (s : Scale Q.q P), B ≤ s.b → c₀ ≤ P.c →
      ∀ d : Digit s, d.low →
      s.m * (log d.R)^D + log (((s.N:ℝ)-d.j)^2) ≤ Q.c * (s.N-d.j:ℝ) := by
  have hc := Q.c_pos
  obtain ⟨X,hX⟩ := eventually_atTop.mp (polylog ((100*(2/c₀^2))^D) D one_pos)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (max X (14/Q.c)))] with B hB P s hb hp d hd
  obtain ⟨hx,hb'⟩ := max_le_iff.mp (hB.trans (Nat.cast_le.mpr hb))
  have hb0 : 1 ≤ (s.b:ℝ) := by exact_mod_cast s.b_pos
  have hm : 1 ≤ (s.m:ℝ) := by exact_mod_cast s.m_pos
  have hlog : (log d.R)^D ≤ (s.b:ℝ) := by
    have hpow := hX s.b hx
    rw [one_mul,← mul_pow] at hpow
    rw [d.R_low hd,log_pow]
    push_cast
    refine (pow_le_pow_left₀ (mul_nonneg (by norm_num) (log_nonneg hm)) ?_ D).trans hpow
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (log_scale s hc₀ hp) (by norm_num)
  have hd' : 2 * (d.j:ℝ) < s.N := by exact_mod_cast hd
  have hk : 0 < (s.N:ℝ) - d.j := sub_pos.mpr (by exact_mod_cast d.lt)
  have hlog' : log (((s.N:ℝ)-d.j)^2) ≤ 6 * s.m := by
    have h := log_le_log hk ((sub_le_self _ (Nat.cast_nonneg _)).trans s.N_le)
    rw [log_pow] at h ⊢
    push_cast at h ⊢
    linarith only [h, log_le_self (zero_le_one.trans hm)]
  have hcrit := (div_le_iff₀ hc).mp hb'
  have hroom := mul_le_mul_of_nonneg_right hcrit
    (show 0 ≤ (s.m:ℝ)*s.b by positivity)
  have hlim := mul_lt_mul_of_pos_left hd' hc
  rw [Scale.N,Nat.cast_mul,Nat.cast_pow] at hlim hlog' ⊢
  linarith only [hlim,hroom,hlog',mul_le_mul_of_nonneg_left hlog (zero_le_one.trans hm),
    mul_le_mul_of_nonneg_left hb0 (zero_le_one.trans hm)]

private theorem initial (Q : DigitPrime K) :
    ∀ᶠ m : ℕ in atTop, outputWidth Q m ≤ 3 * m * Q.c := by
  have hc := Q.c_pos
  filter_upwards [OrbitSurplus.width hc.le (show Q.c < 2*Q.c by linarith)
    (2*Q.C + log 2),eventually_ge_atTop 1] with m h hm
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hs := (sqrt_le_sqrt (log_le_self (zero_le_one.trans hm'))).trans
    (sqrt_le_self_iff.mpr (Or.inr hm'))
  unfold outputWidth extra
  linarith only [h,mul_le_mul_of_nonneg_right hs hc.le]

/-- A single cutoff for all scales of all exponents with a given regularity floor. -/
theorem uniform (Q : DigitPrime K) (D : ℕ) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∀ᶠ B : ℕ in atTop, ∀ {P : ScaleParams} (s : Scale Q.q P), B ≤ s.b → c₀ ≤ P.c →
      Fits Q D s := by
  obtain ⟨i,hi⟩ := eventually_atTop.mp (initial Q)
  obtain ⟨j,hj⟩ := eventually_atTop.mp (high D Q.c_pos)
  filter_upwards [eventually_ge_atTop i,eventually_ge_atTop j,low Q D hc₀]
    with B hB hB' hl P s hb hp
  have hm := hb.trans s.b_le_m
  constructor
  · have hN : 3 * (s.m:ℝ) ≤ s.N := by
      rw [Scale.N,Nat.cast_mul,Nat.cast_pow,mul_comm]
      exact mul_le_mul_of_nonneg_left
        (by nlinarith only [show 2 ≤ (s.b:ℝ) by exact_mod_cast s.b_ge]) (Nat.cast_nonneg _)
    exact (hi _ (hB.trans hm)).trans ((mul_le_mul_of_nonneg_right hN Q.c_pos.le).trans
      ((le_add_of_nonneg_right (slack_nonneg _)).trans
        (le_add_of_nonneg_right (credit_nonneg s.m_le_N))))
  intro d
  apply advance d.lt
  rw [add_assoc,← le_sub_iff_add_le',add_sub_right_comm,← sub_mul,mul_comm _ Q.c]
  by_cases hd : d.low
  · rw [ite_eq_left hd]
    exact (hl s hb hp d hd).trans (le_add_of_nonneg_right (slack_nonneg _))
  · rw [ite_eq_right hd,one_mul,Digit.R,d.r_high hd]
    exact hj _ (hB'.trans hm) _ (by rw [le_sub_iff_add_le,add_comm]; exact_mod_cast d.lt)

theorem eventually_fits (Q : DigitPrime K) (D : ℕ) :
    ∀ᶠ s in Scale.large Q.q P, Fits Q D s := by
  filter_upwards [Scale.tendsto_b.eventually (uniform Q D P.c_pos)] with s h
  exact h s le_rfl le_rfl

end FieldTarget.OrbitFits

#print axioms FieldTarget.OrbitFits.polylog
#print axioms FieldTarget.OrbitFits.high
#print axioms FieldTarget.OrbitFits.increment
#print axioms FieldTarget.OrbitFits.advance
#print axioms FieldTarget.OrbitFits.log_scale
#print axioms FieldTarget.OrbitFits.uniform
#print axioms FieldTarget.OrbitFits.eventually_fits
