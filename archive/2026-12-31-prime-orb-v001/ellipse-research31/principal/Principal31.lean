import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Finite interpolation with a uniform extrapolation error. -/
noncomputable section
open Finset
namespace E31.Principal

def modes (x a : ℕ → ℝ) (m k : ℕ) := ∑ j ∈ range m, a j * (x j)^k

theorem lift_modes {x : ℕ → ℝ} (hx : Function.Injective x) (b : ℕ → ℝ)
    (m : ℕ) (c : ℝ) :
    ∃ a, modes x a (m+1) 0 = c ∧
      ∀ k, modes x a (m+1) (k+1) - x m * modes x a (m+1) k = modes x b m k := by
  let d (j : ℕ) := b j / (x j - x m)
  let a (j : ℕ) := if j = m then c - ∑ i ∈ range m, d i else d j
  have ha (j : ℕ) (hj : j ∈ range m) : a j = d j :=
    ite_eq_right (mem_range.mp hj).ne
  refine ⟨a, ?_, ?_⟩
  · simp only [modes, sum_range_succ, pow_zero, mul_one]
    rw [sum_congr rfl ha, show a m = c - ∑ i ∈ range m, d i from ite_eq_left rfl]
    ring
  intro k
  unfold modes
  rw [sum_range_succ, sum_range_succ, mul_add, mul_sum]
  have he : (∑ j ∈ range m, a j * x j ^ (k+1)) -
      (∑ j ∈ range m, x m * (a j * x j ^ k)) = ∑ j ∈ range m, b j * x j ^ k := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl (fun j hj => ?_)
    have hn : x j - x m ≠ 0 := sub_ne_zero.mpr (hx.ne (mem_range.mp hj).ne)
    have hh : a j * (x j - x m) = b j := by rw [ha j hj]; exact div_mul_cancel₀ _ hn
    rw [← hh, pow_succ]
    ring
  rw [← he, pow_succ (x m)]
  ring

theorem interp {x : ℕ → ℝ} (hx : Function.Injective x) (m : ℕ)
    (hr : ∀ j < m, |x j| ≤ 1/8)
    (f : ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B) (hf : ∀ k : ℕ, |f k| * 8^k ≤ B) :
    ∃ a, (∀ k < m, modes x a m k = f k) ∧
      ∀ k, |modes x a m k - f k| ≤ B * (2/7)^m := by
  induction m generalizing f B with
  | zero =>
    refine ⟨fun _ => 0, fun _ h => by omega, fun k => ?_⟩
    simp only [modes, range_zero, sum_empty, zero_sub, abs_neg, pow_zero, mul_one]
    exact (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ (by norm_num :
      (1:ℝ) ≤ 8) : (1:ℝ) ≤ 8^k)).trans (hf k)
  | succ m ih =>
    let g (k : ℕ) := f (k+1) - x m * f k
    have hx0 := hr m (Nat.lt_succ_self m)
    have hg (k : ℕ) : |g k| * 8^k ≤ B/4 := by
      have h1 := hf (k+1)
      rw [pow_succ] at h1
      have h2 := mul_le_mul hx0 (hf k) (by positivity) (by norm_num)
      unfold g
      apply (mul_le_mul_of_nonneg_right (abs_sub _ _) (by positivity : (0:ℝ) ≤ 8^k)).trans
      rw [abs_mul]
      linarith
    obtain ⟨b,hb,eb⟩ := ih (fun j hj => hr j (by omega)) g (B/4) (by positivity) hg
    obtain ⟨a,h0,ha⟩ := lift_modes hx b m (f 0)
    have step (k : ℕ) : modes x a (m+1) (k+1) - f (k+1) =
        (modes x b m k - g k) + x m * (modes x a (m+1) k - f k) := by
      unfold g
      rw [← ha k]
      ring
    refine ⟨a, ?_, ?_⟩
    · intro k
      induction k with
      | zero => exact fun _ => h0
      | succ k hk =>
        intro h
        apply sub_eq_zero.mp
        rw [step, hb k (by omega), hk (by omega)]
        ring
    intro k
    induction k with
    | zero => rw [h0, sub_self, abs_zero]; positivity
    | succ k hk =>
      rw [step]
      apply (abs_add_le _ _).trans
      rw [abs_mul]
      apply (add_le_add (eb k) (mul_le_mul hx0 hk (abs_nonneg _) (by norm_num))).trans
      rw [pow_succ]
      exact le_of_eq (by ring)

theorem principal_sharp (R : ℕ) (hR : 0 < R) :
    ∃ a : ℕ → ℝ,
      (∀ k < 2*R, 1 + (∑ j ∈ range (2*R), a j * (-(j:ℝ)/(16*R))^k) =
        if k < R then 0 else 1) ∧
      ∀ k ≥ R, |(1 + ∑ j ∈ range (2*R), a j * (-(j:ℝ)/(16*R))^k) - 1| ≤
        (32/49)^R / 8 := by
  let x (j : ℕ) := -(j:ℝ)/(16*R)
  have hpos : (0 : ℝ) < 16*R := by positivity
  have hx : Function.Injective x := by
    intro i j h
    have he : -(i:ℝ) = -(j:ℝ) := (div_left_inj₀ hpos.ne').mp h
    exact_mod_cast neg_injective he
  have hr (j : ℕ) (hj : j < 2*R) : |x j| ≤ 1/8 := by
    unfold x
    rw [abs_div, abs_neg, abs_of_nonneg (Nat.cast_nonneg j), abs_of_pos hpos, div_le_iff₀ hpos]
    have h : (j:ℝ) < 2*R := by exact_mod_cast hj
    linarith
  let f (k : ℕ) : ℝ := if k < R then -1 else 0
  have hf (k : ℕ) : |f k| * 8^k ≤ 8^(R-1) := by
    by_cases hk : k < R
    · simp only [f, ite_eq_left hk, abs_neg, abs_one, one_mul]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    · simp only [f, ite_eq_right hk, abs_zero, zero_mul]
      positivity
  obtain ⟨a,ha,ea⟩ := interp hx (2*R) hr f (8^(R-1)) (by positivity) hf
  refine ⟨a, ?_, ?_⟩
  · intro k hk
    change 1 + modes x a (2*R) k = _
    rw [ha k hk]
    unfold f
    split <;> ring
  intro k hk
  change |(1 + modes x a (2*R) k) - 1| ≤ _
  have he := ea k
  rw [show f k = 0 from ite_eq_right (not_lt.mpr hk), sub_zero] at he
  rw [add_sub_cancel_left]
  apply he.trans
  apply le_of_eq
  rw [eq_div_iff (by norm_num : (8:ℝ) ≠ 0), mul_right_comm, ← pow_succ,
    Nat.sub_add_cancel hR, pow_mul, ← mul_pow]
  norm_num

theorem principal (R : ℕ) (hR : 0 < R) :
    ∃ N : ℕ, 0 < N ∧ N ≤ 16*R ∧ ∃ a : ℕ → ℝ, ∃ L : ℕ, L ≤ N ∧
      (∀ k < R, 1 + (∑ j ∈ range L, a j * (-(j:ℝ)/N)^k) = 0) ∧
      ∀ k ≥ R, 1/2 ≤ 1 + (∑ j ∈ range L, a j * (-(j:ℝ)/N)^k) ∧
        1 + (∑ j ∈ range L, a j * (-(j:ℝ)/N)^k) ≤ 2 := by
  obtain ⟨a,ha,ea⟩ := principal_sharp R hR
  refine ⟨16*R, by omega, le_rfl, a, 2*R, by omega, ?_, ?_⟩
  · intro k hk
    push_cast
    rw [ha k (by omega), ite_eq_left hk]
  intro k hk
  push_cast
  obtain ⟨hl,hu⟩ := abs_le.mp (ea k hk)
  have h1 : (32/49:ℝ)^R ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  constructor <;> linarith

#print axioms lift_modes
#print axioms interp
#print axioms principal_sharp
#print axioms principal
end E31.Principal
