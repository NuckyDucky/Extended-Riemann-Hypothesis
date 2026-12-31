import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
namespace E31.Eps
open Finset
local instance prime23 : Fact (Nat.Prime 23) := ⟨by decide⟩

def table : ℕ → ℤ
  | 1 | 21 => 1
  | 2 | 20 => 2
  | 3 | 5 | 7 | 11 | 15 | 17 | 19 => 3
  | 4 | 6 | 8 | 10 | 12 | 14 | 16 | 18 => 4
  | 9 | 13 => 5
  | _ => 0

def pref (n : ℕ) : ℤ := table (n % 23)
def diff (n : ℕ) : ℤ := pref n - pref (n-1)
def epsilon : ArithmeticFunction ℝ := ⟨fun n => (diff n : ℝ), by simp [diff]⟩

private theorem cert : ∀ i : Fin 23,
    table i ≤ 5 ∧ -1 ≤ diff (i.val+1) ∧ diff (i.val+1) ≤ 1 ∧
    (diff (i.val+1) : ZMod 23) = ((i.val : ZMod 23)+1) ^ (23 / 2 : ℕ) := by
  decide +kernel

theorem pref_le (n : ℕ) : pref n ≤ 5 := (cert ⟨n%23, by omega⟩).1

theorem diff_legendre (n : ℕ) : diff n = legendreSym 23 n := by
  cases n with
  | zero => simp [diff]
  | succ m =>
    have hd : diff (m+1) = diff (m%23+1) := by
      simp only [diff, pref, Nat.add_sub_cancel, Nat.mod_mod, Nat.mod_add_mod]
    obtain ⟨_,h₁,h₂,h₃⟩ := cert ⟨m%23, by omega⟩
    change -1 ≤ diff (m%23+1) at h₁
    change diff (m%23+1) ≤ 1 at h₂
    change (diff (m%23+1) : ZMod 23) = (↑(m%23 : ℕ)+1) ^ (23/2 : ℕ) at h₃
    rw [ZMod.natCast_mod] at h₃
    have he : (diff (m+1) : ZMod 23) = (legendreSym 23 (↑(m+1 : ℕ)) : ZMod 23) := by
      rw [hd, h₃, legendreSym.eq_pow, Int.cast_natCast, Nat.cast_add, Nat.cast_one]
    rw [ZMod.intCast_eq_intCast_iff', hd] at he
    rw [hd]
    by_cases h0 : ((↑(m+1 : ℕ) : ℤ) : ZMod 23) = 0
    · have := (legendreSym.eq_zero_iff 23 _).mpr h0
      omega
    · rcases legendreSym.eq_one_or_neg_one 23 h0 with h | h <;> omega

theorem epsilon_eq (n : ℕ) : epsilon n = (legendreSym 23 n : ℝ) := by
  change (diff n : ℝ) = _
  rw [diff_legendre]

theorem epsilon_mul (n m : ℕ) : epsilon (n*m) = epsilon n * epsilon m := by
  rw [epsilon_eq, epsilon_eq, epsilon_eq, Nat.cast_mul, legendreSym.mul, Int.cast_mul]

def harmonic (N : ℕ) : ℝ := ∑ n ∈ Icc 1 N, epsilon n / (n : ℝ)

theorem step (N : ℕ) : harmonic (N+1) = harmonic N +
    ((pref (N+1) : ℝ) - pref N) / ((N : ℝ)+1) := by
  unfold harmonic
  rw [sum_Icc_succ_top (by omega)]
  change _ + (diff (N+1) : ℝ) / ↑(N+1 : ℕ) = _
  simp [diff]

theorem small : harmonic 9 = 5401 / 2520 ∧ ∀ n ≤ 9, harmonic n ≤ 5401 / 2520 := by
  have h0 : harmonic 0 = 0 := by simp [harmonic]
  have h1 : harmonic 1 = 1 / 1 := by
    change harmonic (0+1) = _
    rw [step, h0]
    norm_num [pref, table]
  have h2 : harmonic 2 = 3 / 2 := by
    change harmonic (1+1) = _
    rw [step, h1]
    norm_num [pref, table]
  have h3 : harmonic 3 = 11 / 6 := by
    change harmonic (2+1) = _
    rw [step, h2]
    norm_num [pref, table]
  have h4 : harmonic 4 = 50 / 24 := by
    change harmonic (3+1) = _
    rw [step, h3]
    norm_num [pref, table]
  have h5 : harmonic 5 = 226 / 120 := by
    change harmonic (4+1) = _
    rw [step, h4]
    norm_num [pref, table]
  have h6 : harmonic 6 = 1476 / 720 := by
    change harmonic (5+1) = _
    rw [step, h5]
    norm_num [pref, table]
  have h7 : harmonic 7 = 9612 / 5040 := by
    change harmonic (6+1) = _
    rw [step, h6]
    norm_num [pref, table]
  have h8 : harmonic 8 = 81936 / 40320 := by
    change harmonic (7+1) = _
    rw [step, h7]
    norm_num [pref, table]
  have h9 : harmonic 9 = 777744 / 362880 := by
    change harmonic (8+1) = _
    rw [step, h8]
    norm_num [pref, table]
  constructor
  · rw [h9]
    norm_num
  intro n hn
  interval_cases n <;> norm_num [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9]

def envelope (n : ℕ) : ℝ := harmonic n + (5 - (pref n : ℝ))/((n : ℝ)+1)

theorem envelope_anti : Antitone envelope := by
  apply antitone_nat_of_succ_le
  intro n
  have hp : (pref (n+1) : ℝ) ≤ 5 := by exact_mod_cast pref_le (n+1)
  have ht : (n : ℝ)+1 ≤ ↑(n+1 : ℕ)+1 := by simp
  unfold envelope
  rw [step]
  refine (add_le_add le_rfl (div_le_div_of_nonneg_left (sub_nonneg.mpr hp)
    (by positivity) ht)).trans ?_
  exact le_of_eq (by ring)

theorem harmonic_le_envelope {m n : ℕ} (h : m ≤ n) : harmonic n ≤ envelope m := by
  have hp : (pref n : ℝ) ≤ 5 := by exact_mod_cast pref_le n
  exact (le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr hp)
    (by positivity : 0 ≤ (n : ℝ)+1))).trans (envelope_anti h)

theorem strengthened {n : ℕ} (hn : 9 ≤ n) :
    harmonic n + (5 - (pref n : ℝ))/((n : ℝ)+1) ≤ 5401 / 2520 := by
  refine (envelope_anti hn).trans ?_
  unfold envelope
  rw [small.1]
  norm_num [pref, table]

theorem tail_bound {n : ℕ} (hn : 23 ≤ n) : harmonic n ≤ 31758589 / 15519504 := by
  refine (harmonic_le_envelope hn).trans ?_
  have h9 := small.1
  have h10 : harmonic 10 = 5149 / 2520 := by
    change harmonic (9+1) = _
    rw [step, h9]
    norm_num [pref, table]
  have h11 : harmonic 11 = 54119 / 27720 := by
    change harmonic (10+1) = _
    rw [step, h10]
    norm_num [pref, table]
  have h12 : harmonic 12 = 56429 / 27720 := by
    change harmonic (11+1) = _
    rw [step, h11]
    norm_num [pref, table]
  have h13 : harmonic 13 = 761297 / 360360 := by
    change harmonic (12+1) = _
    rw [step, h12]
    norm_num [pref, table]
  have h14 : harmonic 14 = 735557 / 360360 := by
    change harmonic (13+1) = _
    rw [step, h13]
    norm_num [pref, table]
  have h15 : harmonic 15 = 711533 / 360360 := by
    change harmonic (14+1) = _
    rw [step, h14]
    norm_num [pref, table]
  have h16 : harmonic 16 = 1468111 / 720720 := by
    change harmonic (15+1) = _
    rw [step, h15]
    norm_num [pref, table]
  have h17 : harmonic 17 = 24237167 / 12252240 := by
    change harmonic (16+1) = _
    rw [step, h16]
    norm_num [pref, table]
  have h18 : harmonic 18 = 8305949 / 4084080 := by
    change harmonic (17+1) = _
    rw [step, h17]
    norm_num [pref, table]
  have h19 : harmonic 19 = 153728951 / 77597520 := by
    change harmonic (18+1) = _
    rw [step, h18]
    norm_num [pref, table]
  have h20 : harmonic 20 = 29969815 / 15519504 := by
    change harmonic (19+1) = _
    rw [step, h19]
    norm_num [pref, table]
  have h21 : harmonic 21 = 9743597 / 5173168 := by
    change harmonic (20+1) = _
    rw [step, h20]
    norm_num [pref, table]
  have h22 : harmonic 22 = 9508453 / 5173168 := by
    change harmonic (21+1) = _
    rw [step, h21]
    norm_num [pref, table]
  have h23 : harmonic 23 = 9508453 / 5173168 := by
    change harmonic (22+1) = _
    rw [step, h22]
    norm_num [pref, table]
  unfold envelope
  rw [h23]
  norm_num [pref, table]

theorem bound (n : ℕ) : (∑ k ∈ Icc 1 n, epsilon k / (k : ℝ)) ≤ 5401 / 2520 := by
  rcases le_total n 9 with hn | hn
  · exact small.2 n hn
  have hp : (pref n : ℝ) ≤ 5 := by exact_mod_cast pref_le n
  exact (le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr hp)
    (by positivity : 0 ≤ (n : ℝ)+1))).trans (strengthened hn)

#print axioms pref_le
#print axioms diff_legendre
#print axioms epsilon_eq
#print axioms epsilon_mul
#print axioms step
#print axioms small
#print axioms envelope_anti
#print axioms harmonic_le_envelope
#print axioms tail_bound
#print axioms strengthened
#print axioms bound
end E31.Eps


