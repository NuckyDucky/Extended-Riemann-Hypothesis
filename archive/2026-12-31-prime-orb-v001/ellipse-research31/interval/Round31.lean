import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset
noncomputable section
namespace E31

def mean (c : ℕ) (w : ℤ → ℂ) : ℂ := (∑ k ∈ range c, w k) / c
def block (w : ℤ → ℂ) (i : ℤ) (n : ℕ) : ℂ := ∑ k ∈ range n, w (i + k)

variable {c : ℕ} {w : ℤ → ℂ}

theorem block_add (i : ℤ) (m n : ℕ) :
    block w i (m+n) = block w i m + block w (i+m) n := by
  simp [block, sum_range_add, add_assoc]

theorem block_period (hp : Function.Periodic w (c : ℤ)) (i : ℤ) :
    block w i c = ∑ k ∈ range c, w k := by
  have step (j : ℤ) : block w (j+1) c = block w j c := by
    have e := block_add (w := w) j 1 c
    rw [add_comm 1 c, block_add j c 1] at e
    have he : block w (j+c) 1 = block w j 1 := by simp [block, hp j]
    rw [he, add_comm (block w j c)] at e
    exact (add_left_cancel e).symm
  induction i using Int.induction_on with
  | zero => simp [block]
  | succ n ih => exact (step _).trans ih
  | pred n ih =>
    rw [← step, sub_add_cancel]
    exact ih

theorem block_reduce (hp : Function.Periodic w (c : ℤ)) (i : ℤ) (t q : ℕ) :
    block w i (t+c*q) = block w i t + (q : ℂ) * (∑ k ∈ range c, w k) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, block_add, ih, block_period hp, Nat.cast_succ]
    ring

theorem block_norm (hw : ∀ n, ‖w n‖ ≤ 1) (i : ℤ) (t : ℕ) :
    ‖block w i t‖ ≤ (t : ℝ) := by
  refine (norm_sum_le_of_le (range t) (f := fun j => w (i+j)) (n := fun _ => (1 : ℝ)) (fun j _ => hw (i+j))).trans ?_
  simp

theorem closed_block (a b : ℝ) :
    (∑ k ∈ Icc ⌈a⌉ ⌊b⌋, w k) = block w ⌈a⌉ (⌊b⌋+1-⌈a⌉).toNat := by
  symm
  unfold block
  refine sum_bij (fun j _ => ⌈a⌉ + (j : ℤ)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j hj
    rw [mem_range] at hj
    rw [mem_Icc]
    omega
  · intro j _ k _ h
    omega
  · intro k hk
    rw [mem_Icc] at hk
    exact ⟨(k-⌈a⌉).toNat, mem_range.mpr (by omega), by omega⟩

theorem closed_delta {a b : ℝ} (hab : a ≤ b) :
    |b-a-((⌊b⌋+1-⌈a⌉).toNat : ℝ)| ≤ 1 := by
  have h : ⌈a⌉ ≤ ⌊b⌋ + 1 := by
    apply Int.ceil_le.mpr
    push_cast
    exact hab.trans (Int.lt_floor_add_one b).le
  rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
  push_cast
  rw [abs_le]
  constructor <;> linarith [Int.ceil_lt_add_one a, Int.le_ceil a,
    Int.lt_floor_add_one b, Int.floor_le b]

theorem rounding_scalar {t : ℕ} (ht : t < c) {d : ℝ} (hd : |d| ≤ 1) :
    |(c : ℝ)-t-d| * t + |(t : ℝ)+d| * ((c : ℝ)-t) ≤
      2*(t : ℝ)*(c-t) + |(c : ℝ)-2*t| := by
  obtain ⟨hl,hu⟩ := abs_le.mp hd
  by_cases hz : t = 0
  · subst t
    simpa [abs_of_nonneg (Nat.cast_nonneg c : 0 ≤ (c : ℝ))] using
      mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg c : 0 ≤ (c : ℝ))
  have h1 : 1 ≤ (t : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
  have h2 : (t : ℝ)+1 ≤ c := by exact_mod_cast ht
  rw [abs_of_nonneg (show 0 ≤ (c : ℝ)-t-d by linarith),
      abs_of_nonneg (show 0 ≤ (t : ℝ)+d by linarith)]
  have h : ((c : ℝ)-2*t)*d ≤ |(c : ℝ)-2*t| := (le_abs_self _).trans (by
    rw [abs_mul]
    simpa using mul_le_mul_of_nonneg_left hd (abs_nonneg ((c : ℝ)-2*t)))
  linarith

theorem rounding_parity (c t : ℕ) :
    2*(t : ℝ)*(c-t) + |(c : ℝ)-2*t| ≤
    ((c : ℝ)^2 + (if Even c then 0 else 1)) / 2 := by
  have hs := sq_nonneg (|(c : ℝ)-2*t|-1)
  rw [sub_sq, sq_abs] at hs
  split
  · rename_i h
    obtain ⟨k,hk⟩ := h
    have gap : |(c : ℝ)-2*t| = 0 ∨ 2 ≤ |(c : ℝ)-2*t| := by
      rcases lt_trichotomy t k with hlt | he | hgt
      · right
        apply le_trans _ (le_abs_self _)
        have h : (2 : ℝ) + 2*t ≤ c := by exact_mod_cast (show 2+2*t ≤ c by omega)
        linarith
      · left
        rw [hk, he, Nat.cast_add]
        ring_nf
        simp
      · right
        apply le_trans _ (neg_le_abs _)
        have h : (2 : ℝ) + c ≤ 2*t := by exact_mod_cast (show 2+c ≤ 2*t by omega)
        linarith
    have hq : 0 ≤ |(c : ℝ)-2*t| * (|(c : ℝ)-2*t|-2) := by
      rcases gap with h | h
      · rw [h, zero_mul]
      exact mul_nonneg (abs_nonneg _) (sub_nonneg.mpr h)
    rw [mul_sub, ← sq, sq_abs] at hq
    linarith
  · linarith

theorem rounding_cap {t : ℕ} (ht : t < c) :
    2*(t : ℝ)*(c-t) + |(c : ℝ)-2*t| ≤
    (if c = 1 then (1 : ℝ) else 5 * (c : ℝ) / 9) * c := by
  by_cases h : c = 1
  · subst c
    have : t = 0 := by omega
    norm_num [this]
  rw [ite_eq_right h]
  by_cases h2 : c = 2
  · subst c
    have : t = 0 ∨ t = 1 := by omega
    rcases this with rfl | rfl <;> norm_num
  have hc : 3 ≤ (c : ℝ) := by exact_mod_cast (show 3 ≤ c by omega)
  have hs := sq_nonneg (|(c : ℝ)-2*t|-1)
  rw [sub_sq, sq_abs] at hs
  nlinarith [sq_nonneg ((c : ℝ)-3)]

theorem round_discrepancy (hc : 0 < c) (hp : Function.Periodic w (c : ℤ))
    (hw : ∀ n, ‖w n‖ ≤ 1) {a b : ℝ} (hab : a ≤ b) :
    let t := (⌊b⌋+1-⌈a⌉).toNat % c
    ‖(∑ k ∈ Icc ⌈a⌉ ⌊b⌋, w k) - ((b-a : ℝ) : ℂ) * mean c w‖ * c ≤
      2*(t : ℝ)*(c-t) + |(c : ℝ)-2*t| := by
  let m := (⌊b⌋+1-⌈a⌉).toNat
  let t := m % c
  let d := b-a-(m : ℝ)
  let A := block w ⌈a⌉ t
  let B := block w (⌈a⌉+t) (c-t)
  have ht : t < c := Nat.mod_lt m hc
  have hAB : A+B = ∑ k ∈ range c, w k := by
    unfold A B
    rw [← block_add, Nat.add_sub_of_le ht.le, block_period hp]
  have hm : (m : ℂ) = (t : ℂ) + c * (↑(m/c) : ℂ) := by
    exact_mod_cast (Nat.mod_add_div m c).symm
  have hS := block_reduce hp ⌈a⌉ t (m/c)
  rw [show t+c*(m/c) = m from Nat.mod_add_div m c, ← hAB] at hS
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have ident : ((∑ k ∈ Icc ⌈a⌉ ⌊b⌋, w k) - ((b-a : ℝ) : ℂ) * mean c w) * c =
      (((c : ℝ)-t-d : ℝ) : ℂ)*A - (((t : ℝ)+d : ℝ) : ℂ)*B := by
    rw [closed_block, hS, mean, ← hAB]
    change (A + _ - _) * _ = _
    unfold d
    push_cast
    rw [hm]
    field_simp
    ring
  have ha : ‖A‖ ≤ (t : ℝ) := block_norm hw _ _
  have hb : ‖B‖ ≤ (c : ℝ)-t := by
    rw [← Nat.cast_sub ht.le]
    exact block_norm hw _ _
  dsimp only
  rw [← Complex.norm_natCast c, ← norm_mul, ident, Complex.norm_natCast]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs]
  exact (add_le_add (mul_le_mul_of_nonneg_left ha (abs_nonneg _))
    (mul_le_mul_of_nonneg_left hb (abs_nonneg _))).trans
      (rounding_scalar ht (closed_delta hab))

theorem round_closed (hc : 0 < c) (hp : Function.Periodic w (c : ℤ))
    (hw : ∀ n, ‖w n‖ ≤ 1) {a b : ℝ} (hab : a ≤ b) :
    ‖(∑ k ∈ Icc ⌈a⌉ ⌊b⌋, w k) - ((b-a : ℝ) : ℂ) * mean c w‖ ≤
      if c = 1 then (1 : ℝ) else 5 * (c : ℝ) / 9 := by
  apply le_of_mul_le_mul_right _ (show 0 < (c : ℝ) by exact_mod_cast hc)
  exact (round_discrepancy hc hp hw hab).trans
    (rounding_cap (Nat.mod_lt _ hc))

/-- The worst small row count below N=7 is thirteen. -/
theorem rounding_threshold {X : ℝ} {N : ℕ} (hX : 4225 / 81 ≤ X)
    (hN : 23*(N : ℝ)^2 ≤ 16*X) :
    (2*(N : ℝ)+1) * (5/9) ≤ Real.sqrt X := by
  rw [Real.le_sqrt (by positivity) (by linarith)]
  by_cases h : N ≤ 6
  · have hn : (N : ℝ) ≤ 6 := by exact_mod_cast h
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  have hn : 7 ≤ (N : ℝ) := by exact_mod_cast (show 7 ≤ N by omega)
  nlinarith [sq_nonneg ((N : ℝ)-7)]

#print axioms rounding_threshold
#print axioms block_period
#print axioms closed_delta
#print axioms rounding_scalar
#print axioms rounding_parity
#print axioms round_discrepancy
#print axioms round_closed

end E31
