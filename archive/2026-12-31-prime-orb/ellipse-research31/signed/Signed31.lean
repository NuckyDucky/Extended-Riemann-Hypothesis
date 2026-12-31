import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

open Finset
noncomputable section
namespace E31.Signed

def S (a : ℕ → ℝ) (n : ℕ) := ∑ j ∈ Icc 1 n, a j
def H (a : ℕ → ℝ) (n : ℕ) := ∑ j ∈ Icc 1 n, a j / j
def energy (a : ℕ → ℝ) (n : ℕ) := H a n - S a n / n + 2 / Real.sqrt n

theorem scalar {x y s : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hs : s ≤ Real.sqrt x) :
    s / x - s / y ≤ 2 / Real.sqrt x - 2 / Real.sqrt y := by
  have hy := lt_of_lt_of_le hx hxy
  have ha := Real.sqrt_pos.mpr hx
  have hb := Real.sqrt_pos.mpr hy
  have hmon : 0 ≤ 1/x - 1/y := sub_nonneg.mpr (one_div_le_one_div_of_le hx hxy)
  calc
    _ = s * (1/x - 1/y) := by ring
    _ ≤ Real.sqrt x * (1/x - 1/y) := mul_le_mul_of_nonneg_right hs hmon
    _ = Real.sqrt x / x - Real.sqrt x / y := by ring
    _ ≤ _ := by
      rw [Real.sqrt_div_self', ← Real.sq_sqrt hy.le]
      rw [Real.sqrt_sq hb.le]
      field_simp
      nlinarith [sq_nonneg (Real.sqrt x - Real.sqrt y)]

theorem step {a : ℕ → ℝ} {n : ℕ} (hn : 0 < n) (hs : S a n ≤ Real.sqrt n) :
    energy a (n+1) ≤ energy a n := by
  have e := scalar (show 0 < (n : ℝ) by positivity)
    (show (n : ℝ) ≤ ((n+1 : ℕ) : ℝ) by exact_mod_cast Nat.le_succ n) hs
  have h1 : H a (n+1) = H a n + a (n+1) / ((n+1 : ℕ) : ℝ) :=
    sum_Icc_succ_top (by omega : 1 ≤ n+1) (fun j => a j / (j : ℝ))
  have h2 : S a (n+1) = S a n + a (n+1) := sum_Icc_succ_top (by omega) a
  unfold energy
  rw [h1, h2, add_div]
  linarith

theorem tail {a : ℕ → ℝ} {m N : ℕ} (hm : 0 < m) (h : m ≤ N)
    (hs : ∀ n, m ≤ n → S a n ≤ Real.sqrt n) :
    H a N ≤ H a m - S a m / m + 2 / Real.sqrt m - 1 / Real.sqrt N := by
  have he : energy a N ≤ energy a m := by
    induction N, h using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih => exact (step (hm.trans_le hk) (hs k hk)).trans ih
  have e := div_le_div_of_nonneg_right (hs N h) (Nat.cast_nonneg N : 0 ≤ (N : ℝ))
  rw [Real.sqrt_div_self'] at e
  unfold energy at he
  linarith [show 2 / Real.sqrt N = 1 / Real.sqrt N + 1 / Real.sqrt N by ring]

def Initial (a : ℕ → ℝ) : Prop :=
  ∀ n ∈ Icc 1 23, a n = if n ∈ ({1,6,8,23} : Finset ℕ) then 1
    else if n ∈ ({2,3,13,16} : Finset ℕ) then -1 else 0

theorem eval23 {a : ℕ → ℝ} (hi : Initial a) (f : ℕ → ℝ) :
    (∑ n ∈ Icc 1 23, a n * f n) =
      (f 1 + (f 6 + (f 8 + f 23))) - (f 2 + (f 3 + (f 13 + f 16))) := by
  let P : Finset ℕ := {1,6,8,23}
  let M : Finset ℕ := {2,3,13,16}
  have hp : (Icc 1 23).filter (· ∈ P) = P := by
    ext n
    simp [P]
    omega
  have hm : (Icc 1 23).filter (· ∈ M) = M := by
    ext n
    simp [M]
    omega
  calc
    _ = ∑ n ∈ Icc 1 23, ((if n ∈ P then f n else 0) - (if n ∈ M then f n else 0)) := by
      refine sum_congr rfl fun n hn => ?_
      rw [hi n hn]
      by_cases h : n ∈ P
      · have e : n ∉ M := by simp [P] at h; simp [M]; omega
        change (if n ∈ P then (1 : ℝ) else if n ∈ M then -1 else 0) * _ = _
        simp [h,e]
      · change (if n ∈ P then (1 : ℝ) else if n ∈ M then -1 else 0) * _ = _
        by_cases e : n ∈ M <;> simp [h,e]
    _ = _ := by
      rw [sum_sub_distrib, ← sum_filter, ← sum_filter, hp, hm]
      norm_num [P,M]

theorem values {a : ℕ → ℝ} (hi : Initial a) :
    S a 23 = 0 ∧ H a 23 = 5201/14352 := by
  constructor
  · simpa [S] using eval23 hi (fun _ => 1)
  · unfold H
    simp_rw [div_eq_mul_inv]
    rw [eval23 hi (fun n => (n : ℝ)⁻¹)]
    norm_num

theorem small {a : ℕ → ℝ} (hi : Initial a) {N : ℕ} (hn : N ≤ 23) :
    H a N ≤ 1 := by
  have h : (Icc 1 23).filter (· ≤ N) = Icc 1 N := by
    ext n
    simp only [mem_filter, mem_Icc]
    omega
  have he : H a N = ∑ n ∈ Icc 1 23, a n * (if n ≤ N then (n : ℝ)⁻¹ else 0) := by
    unfold H
    rw [← h, sum_filter]
    simp [mul_ite, div_eq_mul_inv]
  rw [he, eval23 hi (fun n => if n ≤ N then (n : ℝ)⁻¹ else 0)]
  interval_cases N <;> norm_num

theorem signed_tail {a : ℕ → ℝ} (hi : Initial a)
    (hs : ∀ n, 23 ≤ n → (∑ j ∈ Icc 1 n, a j) ≤ Real.sqrt n)
    {N : ℕ} (hn : 23 ≤ N) :
    (∑ j ∈ Icc 1 N, a j / j) ≤ 5201/14352 + 2 / Real.sqrt 23 - 1 / Real.sqrt N := by
  obtain ⟨hS,hH⟩ := values hi
  change H a N ≤ _
  simpa only [hS,hH,zero_div,sub_zero,Nat.cast_ofNat] using
    tail (a := a) (by decide : 0 < 23) hn hs

theorem signed_bound {a : ℕ → ℝ} (hi : Initial a)
    (hs : ∀ n, 23 ≤ n → (∑ j ∈ Icc 1 n, a j) ≤ Real.sqrt n)
    (N : ℕ) : (∑ j ∈ Icc 1 N, a j / j) ≤ 1 := by
  rcases le_total N 23 with hn | hn
  · exact small hi hn
  have h : 4 ≤ Real.sqrt 23 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have ht : 2 / Real.sqrt 23 ≤ 1/2 := by
    rw [div_le_iff₀ (by positivity : 0 < Real.sqrt 23)]
    linarith
  exact (signed_tail hi hs hn).trans (by linarith [show 0 ≤ 1 / Real.sqrt N by positivity])

#print axioms scalar
#print axioms tail
#print axioms values
#print axioms small
#print axioms signed_tail
#print axioms signed_bound
end E31.Signed
