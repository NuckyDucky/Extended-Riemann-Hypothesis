import GaussianAbsMass

/-! Exact finite summation by parts with positive Gaussian drops. This
allows signed ordered-prefix estimates, without absolute coefficient sums. -/
namespace ERH.ExternalResearch
open Finset
open scoped BigOperators
noncomputable section

def gaussianIndexWeight (t : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-Real.pi*((n:ℝ)*t)^2)

def signedPrefix (b : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range (N+1), b n

theorem gaussianIndexWeight_antitone {t : ℝ} (ht : 0 ≤ t) :
    Antitone (gaussianIndexWeight t) := by
  intro n m hnm
  unfold gaussianIndexWeight
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr Real.pi_pos.le)
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hnm) ht) 2

theorem gaussian_finite_prefix_identity (b : ℕ → ℝ) (t : ℝ) (N : ℕ) :
    (∑ n ∈ Finset.range (N+1), b n*gaussianIndexWeight t n) =
      signedPrefix b N * gaussianIndexWeight t N +
      ∑ n ∈ Finset.range N, signedPrefix b n *
        (gaussianIndexWeight t n-gaussianIndexWeight t (n+1)) := by
  induction N with
  | zero => simp [signedPrefix]
  | succ N ih =>
    rw [show N+1+1 = (N+1)+1 by rfl,Finset.sum_range_succ,ih]
    have h : signedPrefix b (N+1) = signedPrefix b N + b (N+1) := by
      unfold signedPrefix
      rw [Finset.sum_range_succ]
    rw [h,Finset.sum_range_succ]
    ring

theorem gaussian_finite_prefix_le {b A : ℕ → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (N : ℕ) (hA : ∀ n ≤ N, signedPrefix b n ≤ A n) :
    (∑ n ∈ Finset.range (N+1), b n*gaussianIndexWeight t n) ≤
      A N * gaussianIndexWeight t N +
      ∑ n ∈ Finset.range N, A n *
        (gaussianIndexWeight t n-gaussianIndexWeight t (n+1)) := by
  rw [gaussian_finite_prefix_identity]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_right (hA N le_rfl) (Real.exp_pos _).le
  · apply Finset.sum_le_sum
    intro n hn
    exact mul_le_mul_of_nonneg_right (hA n (Nat.le_of_lt (Finset.mem_range.mp hn)))
      (sub_nonneg.mpr (gaussianIndexWeight_antitone ht (Nat.le_succ n)))

end
end ERH.ExternalResearch

#print axioms ERH.ExternalResearch.gaussianIndexWeight_antitone
#print axioms ERH.ExternalResearch.gaussian_finite_prefix_identity
#print axioms ERH.ExternalResearch.gaussian_finite_prefix_le
