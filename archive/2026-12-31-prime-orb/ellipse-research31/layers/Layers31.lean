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

theorem centered_bound {μ : ℤ → ℂ} {c : ℕ} (hc : 0 < c)
    (hp : Function.Periodic μ (2 * (c : ℤ)))
    (hz : ∑ j ∈ range (2*c), μ j = 0)
    (hu : ∀ s, ‖μ s‖ ≤ 1) (N : ℕ) :
    ‖∑ s ∈ Icc (-(N:ℤ)) N, μ s‖ ≤ (c : ℝ) := by
  have he : (∑ j ∈ range (2*N+1), μ (-(N:ℤ)+j)) =
      ∑ s ∈ Icc (-(N:ℤ)) N, μ s := by
    refine sum_bij (fun j _ => -(N:ℤ)+j) ?_ ?_ ?_ (fun _ _ => rfl)
    · simp only [mem_range, mem_Icc]; intros; omega
    · intros; omega
    · intro s hs
      rw [mem_Icc] at hs
      refine ⟨(s+N).toNat, mem_range.mpr (by omega), by omega⟩
  rw [← he]
  exact consecutive_bound hc hp hz hu _ _

/-- Peel off the bottom level. Only centered partial sums are necessary. -/
theorem radial_bound {μ : ℤ → ℂ} {C : ℝ}
    (hb : ∀ n : ℕ, ‖∑ s ∈ Icc (-(n:ℤ)) n, μ s‖ ≤ C)
    {f : ℕ → ℝ} (hf : Antitone f)
    (N : ℕ) (b : ℝ) (h : b ≤ f N) :
    ‖∑ s ∈ Icc (-(N:ℤ)) N, ((f s.natAbs - b : ℝ) : ℂ) * μ s‖ ≤
      (f 0 - b) * C := by
  induction N generalizing b with
  | zero =>
    have hμ : ‖μ 0‖ ≤ C := by simpa using hb 0
    simpa [-Complex.ofReal_sub, Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr h)]
      using mul_le_mul_of_nonneg_left hμ (sub_nonneg.mpr h)
  | succ N ih =>
    let v (s : ℤ) := ((f s.natAbs - f (N+1) : ℝ) : ℂ) * μ s
    have hs : (∑ s ∈ Icc (-(N:ℤ)) N, v s) =
        ∑ s ∈ Icc (-((N+1:ℕ):ℤ)) ((N+1:ℕ):ℤ), v s := by
      apply sum_subset
      · intro i hi
        simp only [mem_Icc] at hi ⊢
        omega
      · intro i hi hi'
        simp only [mem_Icc] at hi hi'
        have he : i.natAbs = N+1 := by omega
        simp [v, he]
    have hd (s : ℤ) : ((f s.natAbs - b : ℝ) : ℂ) * μ s =
        v s + ((f (N+1) - b : ℝ) : ℂ) * μ s := by
      unfold v
      push_cast
      ring
    simp_rw [hd]
    rw [sum_add_distrib, ← hs, ← mul_sum]
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr h)]
    refine (add_le_add (ih (f (N+1)) (hf (Nat.le_succ N)))
        (mul_le_mul_of_nonneg_left (hb (N+1)) (sub_nonneg.mpr h))).trans ?_
    exact le_of_eq (by ring)

theorem weighted_layers {μ : ℤ → ℂ} {c : ℕ} (hc : 0 < c)
    (hp : Function.Periodic μ (2 * (c : ℤ)))
    (hz : ∑ j ∈ range (2*c), μ j = 0)
    (hu : ∀ s, ‖μ s‖ ≤ 1) (X : ℝ) (N : ℕ) :
    ‖∑ s ∈ Icc (-(N:ℤ)) N, (len X s : ℂ) * μ s‖ ≤ (c : ℝ) * Real.sqrt X := by
  let f (n : ℕ) := len X n
  have hf : Antitone f := by
    intro i j hij
    unfold f len
    apply Real.sqrt_le_sqrt
    push_cast
    have h : (i : ℝ) ≤ j := by exact_mod_cast hij
    have h2 := pow_le_pow_left₀ (show 0 ≤ (i : ℝ) by positivity) h 2
    linarith
  have he (s : ℤ) : f s.natAbs = len X s := by
    unfold f len
    rw [Int.natCast_natAbs]
    simp
  have ht := radial_bound (centered_bound hc hp hz hu) hf N 0 (Real.sqrt_nonneg _)
  have hzero : f 0 = Real.sqrt X := by simp [f, len]
  simp only [hzero, he, sub_zero] at ht
  rw [mul_comm]
  exact ht

/-- The largest cutoff needed here is (65/9)^2, at N = 6. -/
theorem sharp_row_cutoff {X : ℝ} (hX : (65/9:ℝ)^2 ≤ X) {N : ℕ}
    (hn : 23*(N:ℝ)^2 ≤ 16*X) (c : ℕ) :
    ((c : ℝ) * Real.sqrt X + (2*(N:ℝ)+1) * (5*c/9)) / 2 ≤
      (c : ℝ) * Real.sqrt X := by
  have hs := Real.sq_sqrt (show 0 ≤ X by nlinarith)
  have h : (2*(N:ℝ)+1)*(5/9) ≤ Real.sqrt X := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg X)
    rw [hs]
    rcases le_or_gt N 6 with h | h
    · have h6 : (N:ℝ) ≤ 6 := by exact_mod_cast h
      have hh : (2*(N:ℝ)+1)*(5/9) ≤ 65/9 := by linarith
      exact (pow_le_pow_left₀ (by positivity) hh 2).trans hX
    · have h7 : (7:ℝ) ≤ N := by exact_mod_cast (show 7 ≤ N by omega)
      nlinarith [sq_nonneg ((N:ℝ)-7)]
  linarith [mul_le_mul_of_nonneg_left h (show 0 ≤ (c:ℝ) by positivity)]

theorem large_cutoff {X : ℝ} (hX : 64 ≤ X) {N : ℕ}
    (hn : 23*(N:ℝ)^2 ≤ 16*X) (c : ℕ) :
    ((c : ℝ) * Real.sqrt X + (2*(N:ℝ)+1) * (5*c/9)) / 2 ≤
      (c : ℝ) * Real.sqrt X :=
  sharp_row_cutoff (by linarith) hn c

/-- Pass from pointwise rounding to the sharp bound for a half-sum. -/
theorem rounded_layers {μ : ℤ → ℂ} {c : ℕ} (hc : 0 < c)
    (hp : Function.Periodic μ (2 * (c : ℤ)))
    (hz : ∑ j ∈ range (2*c), μ j = 0)
    (hu : ∀ s, ‖μ s‖ ≤ 1) {X : ℝ} (hX : (65/9:ℝ)^2 ≤ X)
    {N : ℕ} (hn : 23*(N:ℝ)^2 ≤ 16*X)
    (W : ℤ → ℂ)
    (hr : ∀ s ∈ Icc (-(N:ℤ)) N, ‖W s - (len X s : ℂ) * μ s‖ ≤ 5*(c:ℝ)/9) :
    ‖∑ s ∈ Icc (-(N:ℤ)) N, W s‖ / 2 ≤ (c:ℝ) * Real.sqrt X := by
  let I := Icc (-(N:ℤ)) N
  let M (s : ℤ) := (len X s : ℂ) * μ s
  have hcard : #I = 2*N+1 := by
    unfold I
    rw [Int.card_Icc]
    omega
  have herr : ‖(∑ s ∈ I, W s) - ∑ s ∈ I, M s‖ ≤ (2*(N:ℝ)+1)*(5*c/9) := by
    rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((sum_le_sum hr).trans ?_)
    rw [sum_const, nsmul_eq_mul, hcard]
    push_cast
    exact le_rfl
  have ht := norm_add_le (∑ s ∈ I, M s) ((∑ s ∈ I, W s) - ∑ s ∈ I, M s)
  rw [add_comm (∑ s ∈ I, M s), sub_add_cancel] at ht
  exact (div_le_div_of_nonneg_right
    (ht.trans (add_le_add (weighted_layers hc hp hz hu X N) herr))
    (by norm_num : (0:ℝ) ≤ 2)).trans (sharp_row_cutoff hX hn c)

#print axioms rounded_layers
#print axioms sharp_row_cutoff
#print axioms period_sum_shift
#print axioms consecutive_bound
#print axioms centered_bound
#print axioms radial_bound
#print axioms weighted_layers
#print axioms large_cutoff

end E31





