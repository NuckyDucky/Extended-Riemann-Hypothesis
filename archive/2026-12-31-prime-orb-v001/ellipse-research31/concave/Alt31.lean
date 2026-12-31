import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

import Mathlib.Algebra.Order.Archimedean.Real.Basic
noncomputable section
namespace E31

open Finset

def normRow (s k : ℤ) : ℤ := if s % 2 = 0 then (s/2+1+2*k)^2+(s/2+1+2*k)*(s/2)+6*(s/2)^2 else 2*(s+k)^2+(s+k)*(-k)+3*(-k)^2
def row (h : ℤ → ℂ) (s k : ℤ) : ℂ := if s % 2 = 0 then h (normRow s k) else -h (normRow s k)
def mean (c : ℕ) (w : ℤ → ℂ) : ℂ := (∑ k ∈ range c, w k) / c
def len (X : ℝ) (s : ℤ) : ℝ := Real.sqrt (X - 23*(s:ℝ)^2/16)

private def parity31 (s : ℤ) : ℝ := if s % 2 = 0 then 1 else -1

def altLength (X : ℝ) (N : ℕ) : ℝ :=
  ∑ s ∈ Icc (-(N:ℤ)) (N:ℤ), len X s * parity31 s

private def oriented (X : ℝ) (N : ℕ) : ℝ := parity31 N * altLength X N

private theorem orient_step (X : ℝ) (n : ℕ) :
    oriented X (n+1) = 2 * len X (↑(n+1 : ℕ)) - oriented X n := by
  let k : ℤ := ↑(n+1 : ℕ)
  have hset : Icc (-k) k = insert (-k) (insert k (Icc (-(n:ℤ)) (n:ℤ))) := by
    ext i
    simp only [mem_Icc, mem_insert]
    dsimp only [k]
    omega
  have hl : -k ∉ insert k (Icc (-(n:ℤ)) (n:ℤ)) := by
    simp only [mem_Icc, mem_insert]
    dsimp only [k]
    omega
  have hr : k ∉ Icc (-(n:ℤ)) (n:ℤ) := by
    simp only [mem_Icc]
    dsimp only [k]
    omega
  have hs : len X (-k) = len X k := by simp [len]
  have he : parity31 (-k) = parity31 k := by
    unfold parity31
    split_ifs <;> first | rfl | omega
  have ht : parity31 (n:ℤ) = -parity31 k := by
    unfold parity31
    dsimp only [k]
    split_ifs <;> first | norm_num; done | omega
  unfold oriented altLength
  change parity31 k * (∑ s ∈ Icc (-k) k, len X s * parity31 s) =
    2 * len X k - parity31 (n:ℤ) * _
  rw [hset, sum_insert hl, sum_insert hr, he, hs, ht]
  by_cases hk : k % 2 = 0 <;> simp only [parity31, hk, ite_true, ite_false] <;> ring

private theorem square31 {a b : ℝ} (hb : 0 ≤ b) (hs : a^2 ≤ b^2) : a ≤ b := by
  by_contra! h
  nlinarith [mul_pos (sub_pos.mpr h) (show 0 < a+b by linarith)]

private theorem len_nat_sq (X : ℝ) (n : ℕ) (hn : 23*(n:ℝ)^2 ≤ 16*X) :
    (len X n)^2 = X - 23*(n:ℝ)^2/16 := by
  unfold len
  rw [Int.cast_natCast, Real.sq_sqrt (by linarith)]

private theorem len_nn31 (X : ℝ) (n : ℕ) : 0 ≤ len X n := Real.sqrt_nonneg _

/-- The oriented symmetric sum lies below the last length. Its deficit costs
at most B. When there is another real row, that length is a lower bound. -/
private theorem orient_sandwich (X B : ℝ) (hB : 0 ≤ B) (n : ℕ)
    (hn : 23*(n:ℝ)^2 ≤ 16*X) (hcap : 23*(2*(n:ℝ)+1) ≤ 16*B^2) :
    oriented X n ≤ len X n ∧
    len X n - oriented X n ≤ B ∧
    (23*((n:ℝ)+1)^2 ≤ 16*X → len X (↑(n+1 : ℕ)) ≤ oriented X n) := by
  induction n with
  | zero =>
    have he : oriented X 0 = len X 0 := by simp [oriented, altLength, parity31]
    rw [he]
    refine ⟨by simp, by simpa using hB, fun h => ?_⟩
    apply square31 (len_nn31 X 0)
    have h1 := len_nat_sq X 1 (by simpa using h)
    have h0 := len_nat_sq X 0 hn
    norm_num at h0 h1 ⊢
    linarith
  | succ n ih =>
    rw [Nat.cast_succ] at hn hcap
    have hn' : 23*(n:ℝ)^2 ≤ 16*X := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
    obtain ⟨hupper, _, hnext⟩ := ih hn' (by linarith)
    specialize hnext hn
    have hs := len_nat_sq X n hn'
    have ht := len_nat_sq X (n+1) (by simpa using hn)
    rw [show ((n+1 : ℕ) : ℝ) = (n:ℝ)+1 by simp] at ht
    have hp := len_nn31 X n
    have hq := len_nn31 X (n+1)
    rw [orient_step]
    refine ⟨by linarith, ?_, fun h => ?_⟩
    · have hgap : len X n ≤ len X (↑(n+1 : ℕ)) + B := by
        apply square31 (add_nonneg hq hB)
        nlinarith [mul_nonneg hq hB]
      linarith
    · have hu := len_nat_sq X (n+1+1) (by simpa using h)
      rw [show ((n+1+1 : ℕ) : ℝ) = (n:ℝ)+1+1 by simp] at hu
      have hmid : len X n + len X (↑(n+1+1 : ℕ)) ≤ 2*len X (↑(n+1 : ℕ)) := by
        apply square31 (by linarith)
        nlinarith [sq_nonneg (len X n - len X (↑(n+1+1 : ℕ)))]
      linarith

theorem altLength_le (X : ℝ) (N : ℕ) (hlo : 23*(N:ℝ)^2 ≤ 16*X)
    (hhi : 16*X < 23*((N:ℝ)+1)^2) :
    |altLength X N| ≤ Real.sqrt (23*(2*(N:ℝ)+1)/16) := by
  let B := Real.sqrt (23*(2*(N:ℝ)+1)/16)
  have hb : 0 ≤ B := Real.sqrt_nonneg _
  have hs : B^2 = 23*(2*(N:ℝ)+1)/16 := Real.sq_sqrt (by positivity)
  obtain ⟨h1,h2,_⟩ := orient_sandwich X B hb N hlo (by linarith)
  have hl : len X N ≤ B := by
    apply square31 hb
    nlinarith [len_nat_sq X N hlo]
  have ha : |oriented X N| ≤ B := abs_le.mpr ⟨by linarith [len_nn31 X N], by linarith⟩
  have he : |parity31 N| = 1 := by unfold parity31; split <;> simp
  rwa [oriented, abs_mul, he, one_mul] at ha

theorem cutoff24 (X : ℝ) (N : ℕ) (hlo : 23*(N:ℝ)^2 ≤ 16*X) (hN : 24 ≤ N) :
    Real.sqrt (23*(2*(N:ℝ)+1)/16) + (2*(N:ℝ)+1) ≤ 2*Real.sqrt X := by
  have h : (24:ℝ) ≤ N := by exact_mod_cast hN
  have hx : 0 ≤ X := by nlinarith [sq_nonneg (N:ℝ)]
  have hl : Real.sqrt (23*(2*(N:ℝ)+1)/16) ≤ 17*(N:ℝ)/48 := by
    apply square31 (by positivity)
    rw [Real.sq_sqrt (by positivity)]
    nlinarith [sq_nonneg ((N:ℝ)-24)]
  have hr : 115*(N:ℝ)/48 ≤ 2*Real.sqrt X := by
    apply square31 (by positivity)
    nlinarith [Real.sq_sqrt hx, sq_nonneg (N:ℝ)]
  linarith

theorem one_weighted (X : ℝ) (N : ℕ) (h : ℤ → ℂ)
    (hp : Function.Periodic h (1 : ℤ)) (hb : ∀ n, ‖h n‖ ≤ 1)
    (hlo : 23*(N:ℝ)^2 ≤ 16*X) (hhi : 16*X < 23*((N:ℝ)+1)^2) (hN : 24 ≤ N) :
    ‖∑ s ∈ Icc (-(N:ℤ)) (N:ℤ), (len X s : ℂ) * mean 1 (row h s)‖ +
      (2*(N:ℝ)+1) ≤ 2*Real.sqrt X := by
  have hc (n : ℤ) : h n = h 0 := by simpa using hp.int_mul_eq n
  have he : (∑ s ∈ Icc (-(N:ℤ)) (N:ℤ), (len X s : ℂ) * mean 1 (row h s)) =
      (altLength X N : ℂ) * h 0 := by
    rw [altLength, Complex.ofReal_sum, sum_mul]
    apply sum_congr rfl
    intro s _
    by_cases hs : s % 2 = 0 <;>
      simp [mean, row, parity31, hs, hc (normRow s 0)]
  rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact (add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (hb 0)).trans
    (altLength_le X N hlo hhi)) le_rfl).trans (cutoff24 X N hlo hN)

#print axioms altLength_le
#print axioms cutoff24
#print axioms one_weighted


def shift (s : ℤ) : ℝ := ((3*s + (if s%2 = 0 then 4 else 0) : ℤ) : ℝ)
def lo (X : ℝ) (s : ℤ) : ℝ := -shift s / 8 - len X s / 2
def hi (X : ℝ) (s : ℤ) : ℝ := -shift s / 8 + len X s / 2

def rowCost (s : ℤ) : ℝ := if s%4 = 0 then 1 else if s%2 = 0 then 1/2 else 3/4

private theorem shift_gap (s t : ℤ) :
    4*(1-rowCost s) ≤ 4*(t:ℝ) + shift s ∨ 4*(t:ℝ) + shift s ≤ -4*(1-rowCost s) := by
  let q := 4*t + (3*s + (if s%2 = 0 then 4 else 0))
  have he : 4*(t:ℝ) + shift s = (q:ℝ) := by simp [q, shift]
  rw [he]
  unfold rowCost
  split_ifs with ha hb
  · norm_num
    exact le_total _ _
  · have hq : 2 ≤ q ∨ q ≤ -2 := by dsimp [q]; split_ifs; omega
    norm_num
    exact_mod_cast hq
  · have hq : 1 ≤ q ∨ q ≤ -1 := by dsimp [q]; split_ifs; omega
    norm_num
    exact_mod_cast hq

/-- Both endpoint errors cannot be large with the same sign away from half-integral centers. -/
theorem closed_row_cost (X : ℝ) (s : ℤ) :
    |((Icc ⌈lo X s⌉ ⌊hi X s⌋).card : ℝ) - len X s| ≤ rowCost s := by
  let a := lo X s
  let b := hi X s
  have hh : 0 ≤ len X s := Real.sqrt_nonneg _
  have hab : a ≤ b := by dsimp [a,b,lo,hi]; linarith
  have hL : b-a = len X s := by dsimp [a,b,lo,hi]; ring
  have hS : 4*(a+b) = -shift s := by dsimp [a,b,lo,hi]; ring
  have h1 := Int.le_ceil a
  have h2 := Int.ceil_lt_add_one a
  have h3 := Int.floor_le b
  have h4 := Int.lt_floor_add_one b
  have hc : ⌈a⌉ ≤ ⌊b⌋+1 := by
    exact_mod_cast (show (⌈a⌉:ℝ) ≤ (⌊b⌋:ℝ)+1 by
      by_contra! h
      have he : ⌊b⌋+1 < ⌈a⌉ := by exact_mod_cast h
      have hf : (⌊b⌋:ℝ)+2 ≤ (⌈a⌉:ℝ) := by
        exact_mod_cast (show ⌊b⌋+2 ≤ ⌈a⌉ by omega)
      linarith)
  have he : ((Icc ⌈a⌉ ⌊b⌋).card : ℝ) = (⌊b⌋:ℝ)+1-(⌈a⌉:ℝ) := by
    exact_mod_cast Int.card_Icc_of_le ⌈a⌉ ⌊b⌋ hc
  change |((Icc ⌈a⌉ ⌊b⌋).card : ℝ) - len X s| ≤ rowCost s
  rw [he, abs_le]
  have hg := shift_gap s (⌊b⌋ + ⌈a⌉)
  rw [Int.cast_add] at hg
  rcases hg with hg|hg <;> constructor <;> linarith

private def debit (N : ℕ) : ℝ := if N%4 < 2 then 0 else 1/2

private theorem cost_step (N : ℕ) :
    debit N + 3/2 = rowCost (-(↑(N+1 : ℕ):ℤ)) + rowCost (↑(N+1 : ℕ)) + debit (N+1) := by
  unfold debit rowCost
  have : N % 4 = 0 ∨ N % 4 = 1 ∨ N % 4 = 2 ∨ N % 4 = 3 := by omega
  rcases this with h|h|h|h <;> simp (disch := omega) only [ite_eq_left, ite_eq_right] <;> norm_num

theorem cost_total (N : ℕ) :
    (∑ s ∈ Icc (-(N:ℤ)) (N:ℤ), rowCost s) ≤ 3*(N:ℝ)/2+1 := by
  suffices (∑ s ∈ Icc (-(N:ℤ)) (N:ℤ), rowCost s) + debit N = 3*(N:ℝ)/2+1 by
    have hd : 0 ≤ debit N := by unfold debit; split <;> norm_num
    linarith
  induction N with
  | zero => norm_num [debit, rowCost]
  | succ n ih =>
    let k : ℤ := ↑(n+1 : ℕ)
    have hset : Icc (-k) k = insert (-k) (insert k (Icc (-(n:ℤ)) (n:ℤ))) := by
      ext i
      simp only [mem_Icc, mem_insert]
      dsimp only [k]
      omega
    have hl : -k ∉ insert k (Icc (-(n:ℤ)) (n:ℤ)) := by
      simp only [mem_Icc, mem_insert]
      dsimp only [k]
      omega
    have hr : k ∉ Icc (-(n:ℤ)) (n:ℤ) := by
      simp only [mem_Icc]
      dsimp only [k]
      omega
    rw [hset, sum_insert hl, sum_insert hr, Nat.cast_succ]
    dsimp only [k]
    linarith [cost_step n]

theorem cutoff6 (X : ℝ) (N : ℕ) (hlo : 23*(N:ℝ)^2 ≤ 16*X) (hN : 6 ≤ N) :
    Real.sqrt (23*(2*(N:ℝ)+1)/16) + (3*(N:ℝ)/2+1) ≤ 2*Real.sqrt X := by
  have h : (6:ℝ) ≤ N := by exact_mod_cast hN
  have hx : 0 ≤ X := by nlinarith [sq_nonneg (N:ℝ)]
  have hl : Real.sqrt (23*(2*(N:ℝ)+1)/16) ≤ 35*(N:ℝ)/48 := by
    apply square31 (by positivity)
    rw [Real.sq_sqrt (by positivity)]
    nlinarith [sq_nonneg ((N:ℝ)-6)]
  have hr : 115*(N:ℝ)/48 ≤ 2*Real.sqrt X := by
    apply square31 (by positivity)
    nlinarith [Real.sq_sqrt hx, sq_nonneg (N:ℝ)]
  linarith

theorem one_closed (X : ℝ) (N : ℕ) (h : ℤ → ℂ)
    (hp : Function.Periodic h (1 : ℤ)) (hb : ∀ n, ‖h n‖ ≤ 1)
    (hlo : 23*(N:ℝ)^2 ≤ 16*X) (hhi : 16*X < 23*((N:ℝ)+1)^2) (hN : 6 ≤ N) :
    ‖∑ s ∈ Icc (-(N:ℤ)) (N:ℤ), ∑ k ∈ Icc ⌈lo X s⌉ ⌊hi X s⌋, row h s k‖ ≤ 2*Real.sqrt X := by
  have hc (n : ℤ) : h n = h 0 := by simpa using hp.int_mul_eq n
  let w := fun s : ℤ => ∑ k ∈ Icc ⌈lo X s⌉ ⌊hi X s⌋, row h s k
  let v := fun s : ℤ => ((len X s * parity31 s : ℝ) : ℂ) * h 0
  let S := Icc (-(N:ℤ)) (N:ℤ)
  have he (s : ℤ) : ‖w s - v s‖ ≤ rowCost s := by
    let J := Icc ⌈lo X s⌉ ⌊hi X s⌋
    have hr (k : ℤ) : row h s k = (parity31 s : ℂ) * h 0 := by
      by_cases hs : s % 2 = 0 <;> simp [row, parity31, hs, hc (normRow s k)]
    have hw : w s - v s = (((J.card:ℝ)-len X s : ℝ) : ℂ) * ((parity31 s : ℂ) * h 0) := by
      dsimp [w,v,J]
      simp only [hr, sum_const, nsmul_eq_mul, Complex.ofReal_sub, Complex.ofReal_natCast, Complex.ofReal_mul]
      ring
    have ha : |parity31 s| = 1 := by unfold parity31; split <;> simp
    rw [hw, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, ha, one_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hb 0)).trans (closed_row_cost X s)
  have hf : ‖(∑ s ∈ S, w s) - ∑ s ∈ S, v s‖ ≤ 3*(N:ℝ)/2+1 := by
    rw [← sum_sub_distrib]
    exact (norm_sum_le _ _).trans ((sum_le_sum fun s _ => he s).trans (cost_total N))
  have hg : ‖∑ s ∈ S, v s‖ ≤ Real.sqrt (23*(2*(N:ℝ)+1)/16) := by
    have hh : (∑ s ∈ S, v s) = (altLength X N : ℂ) * h 0 := by
      rw [altLength, Complex.ofReal_sum, sum_mul]
    rw [hh, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hb 0)).trans (altLength_le X N hlo hhi)
  change ‖∑ s ∈ S, w s‖ ≤ _
  have hh := norm_add_le ((∑ s ∈ S, w s) - ∑ s ∈ S, v s) (∑ s ∈ S, v s)
  rw [sub_add_cancel] at hh
  linarith [cutoff6 X N hlo hN]

#print axioms closed_row_cost
#print axioms cost_total
#print axioms cutoff6
#print axioms one_closed
end E31

