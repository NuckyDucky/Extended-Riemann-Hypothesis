import LiuAveragePhase
import Mathlib.Tactic.IntervalCases

/-!
The even factorial cut dominates the new prime powers in the last half of
the interval. Keeping the factor 1/4 in the balanced coefficient also
pays for rounding an odd endpoint up. This gives an interval estimate
for log p / p with the same leading coefficient as logarithmic length.
-/
noncomputable section
namespace FieldTarget.LiuAverage
open Real Finset LiuParity
open ArithmeticFunction hiding log

def psi (n : ℕ) := ∑ d ∈ range (n+1), vonMangoldt d

def harmonic (n : ℕ) := ∑ d ∈ range (n+1), vonMangoldt d / (d:ℝ)

theorem psi_mono : Monotone psi := by
  intro i j hij
  exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ hij))
    (fun _ _ _ => vonMangoldt_nonneg)

theorem balanced_le_quarter {m : ℕ} (hm : 5 ≤ m) : balanced m ≤ 1/4 := by
  induction m, hm using Nat.le_induction with
  | base => norm_num [balanced,show Nat.centralBinom 5 = 252 by decide]
  | succ m _ ih =>
    rw [balanced_succ]
    exact (mul_le_of_le_one_right (balanced_pos m).le
      ((div_le_one (by positivity)).mpr (by linarith))).trans ih

theorem psi_le_factorial (n : ℕ) : psi n ≤ log (n.factorial:ℝ) := by
  rw [← LiuParity.factorial, LiuParity.count, psi]
  apply sum_le_sum
  intro d hd
  by_cases h : d = 0
  · simp [h]
  rw [nsmul_eq_mul]
  apply le_mul_of_one_le_left vonMangoldt_nonneg
  have hh : 1 ≤ n/d := Nat.div_pos (Nat.le_of_lt_succ (mem_range.mp hd)) (Nat.pos_of_ne_zero h)
  exact_mod_cast hh

theorem upper_half (m : ℕ) :
    psi (2*m) - psi m ≤ log (decode dottieHeight m) := by
  have hq : log (decode dottieHeight m) =
      track (fun d => vonMangoldt d) (2*m) := by
    rw [decode_eq dottie_pos.ne',← even_Q,liu_eq,qlog]
  have hsub : range (m+1) ⊆ range (2*m+1) := range_mono (by omega)
  rw [hq,psi,psi,← sum_sdiff_eq_sub hsub,track]
  calc
    _ = ∑ d ∈ range (2*m+1) \ range (m+1), ((2*m/d)%2) • vonMangoldt d := by
      apply sum_congr rfl
      intro d hd
      simp only [mem_sdiff, mem_range] at hd
      have h : 2*m/d = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
      simp [h]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sdiff_subset
      (fun _ _ _ => smul_nonneg (Nat.zero_le _) vonMangoldt_nonneg)

theorem psi_bound (n : ℕ) : psi n ≤ n * log 4 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n ≤ 8
    · have hf : n.factorial ≤ 4^n := by interval_cases n <;> decide
      have hf' : (n.factorial:ℝ) ≤ 4^n := by exact_mod_cast hf
      rw [← log_pow]
      exact (psi_le_factorial n).trans (log_le_log (by positivity) hf')
    let m := (n+1)/2
    have hm : 5 ≤ m := by unfold m; omega
    have he : 2 * (m:ℝ) ≤ (n:ℝ) + 1 := by
      exact_mod_cast (show 2*m ≤ n+1 by unfold m; omega)
    have hq : log (decode dottieHeight m) = log (balanced m) + m * log 4 := by
      rw [← track_even, liu_eq, ← qlog,even_Q,decode_eq dottie_pos.ne']
    have hb := log_le_log (balanced_pos m) (balanced_le_quarter hm)
    rw [log_div (by norm_num) (by norm_num),log_one] at hb
    have hml : (m:ℝ) * log 4 + m * log 4 - log 4 ≤ n * log 4 := by
      linarith [mul_le_mul_of_nonneg_right he (log_nonneg (by norm_num : (1:ℝ) ≤ 4))]
    have hmn : m < n := by unfold m; omega
    have hnm : n ≤ 2 * m := by unfold m; omega
    linarith only [hml, hq, hb, psi_mono hnm, upper_half m, ih m hmn]

theorem harmonic_floor (n : ℕ) :
    log (n.factorial:ℝ) ≤ n * harmonic n ∧
    n * harmonic n ≤ log (n.factorial:ℝ) + psi n := by
  rw [← LiuParity.factorial,harmonic,mul_sum,LiuParity.count,psi,← sum_add_distrib]
  constructor
  · apply sum_le_sum
    intro d _
    rw [nsmul_eq_mul, mul_div_left_comm, mul_comm (vonMangoldt d)]
    exact mul_le_mul_of_nonneg_right Nat.cast_div_le vonMangoldt_nonneg
  · apply sum_le_sum
    intro d _
    rw [nsmul_eq_mul, mul_div_left_comm, mul_comm (vonMangoldt d), ← add_one_mul]
    have h : (n:ℝ) / d ≤ ↑(n/d) + (1:ℝ) := by
      by_cases hd : d = 0
      · simp [hd]
      rw [div_le_iff₀ (by positivity),mul_comm]
      exact_mod_cast (Nat.lt_mul_div_succ n (Nat.pos_of_ne_zero hd)).le
    exact mul_le_mul_of_nonneg_right h vonMangoldt_nonneg

theorem log_factorial_lower (n : ℕ) :
    (n:ℝ) * (log (n+1) - 1) ≤ log (n.factorial:ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : 0 < (n:ℝ)+1 := by positivity
    have hh := log_le_sub_one_of_pos (show 0 < ((n:ℝ)+1+1)/(n+1) by positivity)
    rw [log_div (by positivity) h.ne',add_div,div_self h.ne'] at hh
    have hh' := mul_le_mul_of_nonneg_left hh h.le
    have he : ((n:ℝ)+1) * (1/(n+1)) = 1 := by field_simp
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,log_mul h.ne' (by positivity)]
    linarith

theorem harmonic_bounds {n : ℕ} (hn : 0 < n) :
    log ((n:ℝ)+1) - 1 ≤ harmonic n ∧ harmonic n ≤ log n + log 4 := by
  have ht : (0:ℝ) < n := by exact_mod_cast hn
  have hf : (n.factorial:ℝ) ≤ (n:ℝ)^n := by exact_mod_cast n.factorial_le_pow
  have hu := log_le_log (show (0:ℝ) < n.factorial by positivity) hf
  rw [log_pow] at hu
  constructor
  · exact (mul_le_mul_iff_right₀ ht).mp ((log_factorial_lower n).trans (harmonic_floor n).1)
  · apply (mul_le_mul_iff_right₀ ht).mp
    rw [mul_add]
    exact (harmonic_floor n).2.trans (add_le_add hu (psi_bound n))

/-- Both endpoints are included, also when either endpoint is log p. -/
theorem interval_weight (P : Finset Nat.Primes) {a b : ℝ} (hab : a ≤ b) (hb : 0 ≤ b)
    (hP : ∀ p ∈ P, a ≤ log p.val ∧ log p.val ≤ b) :
    (∑ p ∈ P, log p.val / p.val) ≤ b - a + (1 + log 4) := by
  let L := ⌈exp a⌉₊ - 1
  let M := ⌊exp b⌋₊
  have hL : L + 1 = ⌈exp a⌉₊ := Nat.sub_add_cancel (Nat.ceil_pos.mpr (exp_pos _))
  have hM : 0 < M := Nat.floor_pos.mpr (one_le_exp hb)
  have hlm : L ≤ M := by
    have h := (Nat.ceil_mono (exp_monotone hab)).trans (Nat.ceil_le_floor_add_one (exp b))
    unfold L M
    omega
  have hlow : a - 1 ≤ harmonic L := by
    have hle : a ≤ log ((L:ℝ)+1) := by
      rw [← Nat.cast_add_one, hL, le_log_iff_exp_le (by positivity)]
      exact Nat.le_ceil _
    by_cases h : L = 0
    · simp [h,harmonic] at hle ⊢
      linarith
    exact (sub_le_sub_right hle 1).trans (harmonic_bounds (Nat.pos_of_ne_zero h)).1
  have hhigh : harmonic M ≤ b + log 4 := by
    apply (harmonic_bounds hM).2.trans
    apply add_le_add_left
    exact (log_le_iff_le_exp (by positivity)).mpr (Nat.floor_le (exp_pos b).le)
  have hsub : P.image (fun p => p.val) ⊆ Ico (L+1) (M+1) := by
    intro m hm
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hm
    have hp' : (0:ℝ) < p.val := by exact_mod_cast p.property.pos
    rw [mem_Ico, hL, Nat.ceil_le]
    exact ⟨(le_log_iff_exp_le hp').mp (hP p hp).1,
      Nat.lt_succ_of_le (Nat.le_floor ((log_le_iff_le_exp hp').mp (hP p hp).2))⟩
  calc
    _ = ∑ d ∈ P.image (fun p => p.val), vonMangoldt d / d := by
      rw [sum_image (s:=P) (g:=fun p : Nat.Primes => p.val)
        (fun p _ q _ he => Subtype.ext he)]
      exact sum_congr rfl fun p _ => by rw [vonMangoldt_apply_prime p.property]
    _ ≤ ∑ d ∈ Ico (L+1) (M+1), vonMangoldt d / d :=
      sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ =>
        div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg d))
    _ = harmonic M - harmonic L := sum_Ico_eq_sub _ (Nat.succ_le_succ hlm)
    _ ≤ _ := by linarith

end FieldTarget.LiuAverage
end

#print axioms FieldTarget.LiuAverage.psi_bound
#print axioms FieldTarget.LiuAverage.harmonic_bounds
#print axioms FieldTarget.LiuAverage.interval_weight
