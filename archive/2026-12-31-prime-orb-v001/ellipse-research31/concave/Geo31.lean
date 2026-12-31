import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Finset
noncomputable section
namespace E31

def len (X : ℝ) (s : ℤ) : ℝ := Real.sqrt (X - 23*(s:ℝ)^2/16)

private def seg (μ : ℤ → ℂ) (a : ℤ) (n : ℕ) := ∑ j ∈ range n, μ (a + j)

private theorem seg_add (μ : ℤ → ℂ) (a : ℤ) (n m : ℕ) :
    seg μ a (n+m) = seg μ a n + seg μ (a+n) m := by
  unfold seg
  rw [sum_range_add]
  simp only [Nat.cast_add, add_assoc]

theorem period_sum_shift {μ : ℤ → ℂ} {p : ℕ}
    (hp : Function.Periodic μ (p : ℤ))
    (hz : ∑ j ∈ range p, μ j = 0) (a : ℤ) :
    ∑ j ∈ range p, μ (a+j) = 0 := by
  have hs (b : ℤ) : seg μ (b+1) p = seg μ b p := by
    have h := (seg_add μ b 1 p).symm.trans
        ((congrArg (seg μ b) (Nat.add_comm 1 p)).trans (seg_add μ b p 1))
    have h1 (x : ℤ) : seg μ x 1 = μ x := by simp [seg]
    rw [h1, h1, hp b, Nat.cast_one, add_comm (μ b)] at h
    exact add_right_cancel h
  change seg μ a p = 0
  induction a using Int.induction_on with
  | zero => simpa [seg] using hz
  | succ n ih => exact (hs _).trans ih
  | pred n ih =>
    have h := hs (-(n : ℤ) - 1)
    rw [sub_add_cancel] at h
    exact h.symm.trans ih

/-- Every interval costs at most half a period, even if it crosses zero. -/
theorem consecutive_bound {μ : ℤ → ℂ} {c : ℕ} (hc : 0 < c)
    (hp : Function.Periodic μ (2 * (c : ℤ)))
    (hz : ∑ j ∈ range (2*c), μ j = 0)
    (hu : ∀ s, ‖μ s‖ ≤ 1) (a : ℤ) (n : ℕ) :
    ‖∑ j ∈ range n, μ (a+j)‖ ≤ (c : ℝ) := by
  have h0 (x : ℤ) : seg μ x (2*c) = 0 :=
    period_sum_shift (by push_cast; exact hp) hz x
  have short (x : ℤ) (m : ℕ) (hm : m ≤ c) : ‖seg μ x m‖ ≤ (c : ℝ) := by
    unfold seg
    refine (norm_sum_le _ _).trans ((sum_le_sum (fun (i : ℕ) _ => hu (x+i))).trans ?_)
    simpa using (Nat.cast_le.mpr hm : (m : ℝ) ≤ (c : ℝ))
  change ‖seg μ a n‖ ≤ (c : ℝ)
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : 2*c ≤ n
    · rw [← Nat.sub_add_cancel hn, seg_add, h0, add_zero]
      exact ih _ (by omega)
    by_cases h : n ≤ c
    · exact short _ _ h
    have he := seg_add μ a n (2*c-n)
    rw [Nat.add_sub_of_le (by omega), h0] at he
    rw [eq_neg_of_add_eq_zero_left he.symm, norm_neg]
    exact short _ _ (by omega)

def jNorm (j s : ℤ) : ℤ := j^2 + (3*s^2-j*s)/2
def jRow (h : ℤ → ℂ) (j s : ℤ) : ℂ := if s % 2 = 0 then h (jNorm j s) else -h (jNorm j s)

/-- Odd D makes the reflection reverse parity. The congruence gives an involution
preserving the norm. Lifting D to 3D² handles each additional factor of 3. -/
theorem reflection_exists (c : ℕ) (hc : 0 < c) :
    ∃ D : ℤ, D % 2 = 1 ∧ ∃ q : ℤ, D*(3*D-1) = 2*(c:ℤ)*q := by
  induction c using Nat.strong_induction_on with
  | ind c ih =>
    rcases (show c%3=0 ∨ c%3=1 ∨ c%3=2 by omega) with h|h|h
    · obtain ⟨D,hd,q,hq⟩ := ih (c/3) (by omega) (by omega)
      refine ⟨3*D^2, ?_, D*(3*D+1)*q, ?_⟩
      · rw [pow_two, Int.mul_emod, Int.mul_emod D D, hd]
        decide
      · rw [show (c:ℤ) = 3*((c/3:ℕ):ℤ) by omega]
        linear_combination 3*D*(3*D+1)*hq
    · let D := (1+2*(c:ℤ))/3
      have he : 3*D-1 = 2*(c:ℤ) := by dsimp [D]; omega
      refine ⟨D, by omega, D, ?_⟩
      rw [he, mul_comm]
    · let D := (1-2*(c:ℤ))/3
      have he : 3*D-1 = -2*(c:ℤ) := by dsimp [D]; omega
      refine ⟨D, by omega, -D, ?_⟩
      rw [he]
      ring

private theorem j_shift {c : ℕ} {h : ℤ → ℂ} (hp : Function.Periodic h (c : ℤ))
    (j s t q : ℤ) (he : (t-s)*(3*(t+s)-j) = 2*(c:ℤ)*q) :
    h (jNorm j t) = h (jNorm j s) := by
  have hh : 3*t^2-j*t = 3*s^2-j*s+q*(c:ℤ)*2 := by linear_combination he
  unfold jNorm
  rw [hh, Int.add_mul_ediv_right _ _ (by decide : (2:ℤ) ≠ 0), ← add_assoc]
  exact hp.int_mul q _

theorem j_period {c : ℕ} {h : ℤ → ℂ} (hp : Function.Periodic h (c : ℤ)) (j : ℤ) :
    Function.Periodic (jRow h j) (2*(c:ℤ)) := by
  intro s
  have he := j_shift hp j s (s+2*(c:ℤ)) (3*(s+2*(c:ℤ)+s)-j) (by ring)
  unfold jRow
  rw [he, show (s+2*(c:ℤ))%2 = s%2 by omega]

private def reflectJ (D j s : ℤ) := s + D*(j-6*s)

theorem j_zero {c : ℕ} (hc : 0 < c) (h : ℤ → ℂ) (hp : Function.Periodic h (c : ℤ))
    (j : ℤ) (hj : j % 2 = 1) : ∑ s ∈ range (2*c), jRow h j s = 0 := by
  obtain ⟨D,hd,q,hq⟩ := reflection_exists c hc
  let p : ℤ := 2*(c:ℤ)
  have hpos : 0 < p := by dsimp [p]; omega
  let F := reflectJ D j
  have hm (s : ℤ) : jRow h j (F s) = - jRow h j s := by
    have he : h (jNorm j (F s)) = h (jNorm j s) := by
      apply j_shift hp j s (F s) (q*(j-6*s)^2)
      dsimp [F, reflectJ]
      linear_combination (j-6*s)^2*hq
    have hodd : (D*(j-6*s))%2 = 1 := by
      rw [Int.mul_emod, hd, show (j-6*s)%2=1 by omega]
      decide
    have hflip : (F s)%2 = 0 ↔ ¬ s%2=0 := by dsimp [F,reflectJ]; omega
    simp only [jRow, he, hflip]
    split_ifs <;> simp_all only [not_true_eq_false, not_false_eq_true, neg_neg]
  let T (s : ℕ) := (F s % p).toNat
  have hT (s : ℕ) : T s ∈ range (2*c) := by
    have := Int.emod_lt_of_pos (F s) hpos
    dsimp [T,p] at *
    rw [mem_range]
    omega
  have hcast (s : ℕ) : (T s:ℤ) = F s % p := Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne')
  have hInv (s : ℕ) (hs : s ∈ range (2*c)) : T (T s) = s := by
    rw [mem_range] at hs
    have ht : F (T s) = (s:ℤ) + (-(2*q*(j-6*s)) - (1-6*D)*(F s / p))*p := by
      rw [hcast, Int.emod_def]
      dsimp [F, reflectJ, p]
      linear_combination -2*(j-6*(s:ℤ))*hq
    have hs' : (s:ℤ) < p := by dsimp [p]; omega
    apply Int.ofNat_inj.mp
    rw [hcast, ht, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) hs']
  have hsub (s : ℕ) : jRow h j (T s) = -jRow h j s := by
    rw [hcast, Int.emod_def, mul_comm p, ← hm]
    exact (j_period hp j).sub_int_mul_eq _
  have hz : (∑ s ∈ range (2*c), jRow h j s) = ∑ s ∈ range (2*c), -jRow h j s := by
    refine sum_bij' (fun s _ => T s) (fun s _ => T s) (fun s _ => hT s)
      (fun s _ => hT s) hInv hInv ?_
    intro s _
    rw [hsub, neg_neg]
  rw [sum_neg_distrib] at hz
  linear_combination hz / 2

theorem j_bound {c : ℕ} (hc : 0 < c) (h : ℤ → ℂ) (hp : Function.Periodic h (c : ℤ))
    (hb : ∀ n, ‖h n‖ ≤ 1) (j : ℤ) (hj : j % 2 = 1) (a b : ℤ) :
    ‖∑ s ∈ Icc a b, jRow h j s‖ ≤ (c:ℝ) := by
  have he : (∑ s ∈ range (b+1-a).toNat, jRow h j (a+s)) =
      ∑ s ∈ Icc a b, jRow h j s := by
    refine sum_bij (fun s _ => a+s) ?_ ?_ ?_ (fun _ _ => rfl)
    · simp only [mem_range, mem_Icc]; intros; omega
    · intros; omega
    · intro s hs
      rw [mem_Icc] at hs
      refine ⟨(s-a).toNat, mem_range.mpr (by omega), by omega⟩
  rw [← he]
  apply consecutive_bound hc (j_period hp j) (j_zero hc h hp j hj)
  intro s
  unfold jRow
  split <;> simpa using hb (jNorm j s)

#print axioms reflection_exists
#print axioms j_period
#print axioms j_zero
#print axioms j_bound
end E31


