import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic

/-! A common Taylor error bound for finite exponential sums and their derivatives. -/

namespace FieldTarget

noncomputable section

def centeredExponentialSum {ι : Type*} (s : Finset ι) (u : ι → ℝ) (A B : ι → ℂ) (z : ℂ) : ℂ :=
  ∑ j ∈ s, (A j * Complex.exp ((u j : ℂ) * z) + B j * Complex.exp (-((u j : ℂ) * z)))

def centeredExponentialSumCoeff {ι : Type*} (s : Finset ι) (u : ι → ℝ) (A B : ι → ℂ)
    (k : ℕ) : ℂ :=
  ∑ j ∈ s, (A j + (-1 : ℂ) ^ k * B j) * (u j : ℂ) ^ k / (k.factorial : ℂ)

private theorem exp_taylor_error_le_first_omitted {v : ℂ} {n : ℕ} {q : ℝ}
    (hq : q ≤ 1 / 2) (hv : ‖v‖ / (n + 1 : ℕ) ≤ q) :
    ‖Complex.exp v - ∑ k ∈ Finset.range n, v ^ k / (k.factorial : ℂ)‖ ≤
      (‖v‖ ^ n / (n.factorial : ℝ)) * (1 + 2 * q) := by
  have hNext : ‖v‖ / ((n + 1).succ : ℝ) ≤ 1 / 2 := by
    refine (div_le_div_of_nonneg_left (norm_nonneg _) (by positivity : 0 < ((n + 1 : ℕ) : ℝ)) ?_).trans
      (hv.trans hq)
    exact_mod_cast (Nat.le_succ (n + 1))
  let s := ∑ k ∈ Finset.range n, v ^ k / (k.factorial : ℂ)
  let t := v ^ n / (n.factorial : ℂ)
  have hTail : ‖Complex.exp v - (s + t)‖ ≤ ‖v‖ ^ (n + 1) / ((n + 1).factorial : ℝ) * 2 := by
    simpa only [Finset.sum_range_succ, s, t] using Complex.exp_bound' hNext
  have hFirst : ‖t‖ = ‖v‖ ^ n / (n.factorial : ℝ) := by
    simp only [t, norm_div, norm_pow, Complex.norm_natCast]
  have hSplit : ‖v‖ ^ (n + 1) / ((n + 1).factorial : ℝ) * 2 =
      (‖v‖ ^ n / (n.factorial : ℝ)) * (2 * (‖v‖ / (n + 1 : ℕ))) := by
    rw [pow_succ, Nat.factorial_succ]
    push_cast
    have hn : 0 < (n : ℝ) + 1 := by positivity
    have hFact : 0 < (n.factorial : ℝ) := by positivity
    field_simp
  change ‖Complex.exp v - s‖ ≤ _
  rw [show Complex.exp v - s = (Complex.exp v - (s + t)) + t by ring]
  calc
    _ ≤ ‖Complex.exp v - (s + t)‖ + ‖t‖ := norm_add_le _ _
    _ ≤ (‖v‖ ^ n / (n.factorial : ℝ)) * (2 * q) + ‖t‖ := by
      refine add_le_add ?_ le_rfl
      apply hTail.trans
      rw [hSplit]
      gcongr
    _ = _ := by rw [hFirst]; ring

/-- Keep the degree-n moment of the amplitudes when bounding the Taylor tail. -/
theorem centeredExponentialSum_error_le_of_moment
    {ι : Type*} (s : Finset ι) (u : ι → ℝ) (A B : ι → ℂ)
    {L r M q : ℝ} (hL : 0 ≤ L) (hU : ∀ j ∈ s, |u j| ≤ L)
    (n : ℕ) (hM : (∑ j ∈ s, (‖A j‖ + ‖B j‖) * (|u j| ^ n / (n.factorial : ℝ))) ≤ M)
    (hcut : L * r / (n + 1 : ℕ) ≤ q) (hq : q ≤ 1 / 2) {z : ℂ} (hz : ‖z‖ ≤ r) :
    ‖centeredExponentialSum s u A B z -
        ∑ k ∈ Finset.range n, centeredExponentialSumCoeff s u A B k * z ^ k‖ ≤
      M * ((1 + 2 * q) * r ^ n) := by
  let p (v : ℂ) := ∑ k ∈ Finset.range n, v ^ k / (k.factorial : ℂ)
  let E := (1 + 2 * q) * r ^ n
  have hr := (norm_nonneg z).trans hz
  have hq₀ : 0 ≤ q := (by positivity : 0 ≤ L * r / (n + 1 : ℕ)).trans hcut
  have hE : 0 ≤ E := by
    dsimp [E]
    positivity
  have hTaylor (v : ℂ) (a : ℝ) (ha₀ : 0 ≤ a) (ha : a ≤ L) (hv : ‖v‖ ≤ a * r) :
      ‖Complex.exp v - p v‖ ≤ (a ^ n / (n.factorial : ℝ)) * E := by
    have hcut' := (div_le_div_of_nonneg_right (hv.trans (mul_le_mul_of_nonneg_right ha hr))
      (by positivity : 0 ≤ ((n + 1 : ℕ) : ℝ))).trans hcut
    refine (exp_taylor_error_le_first_omitted hq hcut').trans ?_
    rw [show (a ^ n / (n.factorial : ℝ)) * E =
      ((a * r) ^ n / (n.factorial : ℝ)) * (1 + 2 * q) by unfold E; rw [mul_pow]; ring]
    gcongr
  have hpoly :
      (∑ j ∈ s, (A j * p ((u j : ℂ) * z) + B j * p (-((u j : ℂ) * z)))) =
        ∑ k ∈ Finset.range n, centeredExponentialSumCoeff s u A B k * z ^ k := by
    calc
      _ = ∑ j ∈ s, ∑ k ∈ Finset.range n,
          (A j + (-1 : ℂ) ^ k * B j) * (u j : ℂ) ^ k / (k.factorial : ℂ) * z ^ k := by
        apply Finset.sum_congr rfl
        intro j _
        unfold p
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro k _
        rw [show -((u j : ℂ) * z) = (-1 : ℂ) * ((u j : ℂ) * z) by ring, mul_pow, mul_pow]
        ring
      _ = _ := by
        rw [Finset.sum_comm]
        simp only [centeredExponentialSumCoeff, Finset.sum_mul]
  rw [centeredExponentialSum, ← hpoly, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j ∈ s, ‖(A j * Complex.exp ((u j : ℂ) * z) + B j * Complex.exp (-((u j : ℂ) * z))) -
        (A j * p ((u j : ℂ) * z) + B j * p (-((u j : ℂ) * z)))‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ s, ((‖A j‖ + ‖B j‖) * (|u j| ^ n / (n.factorial : ℝ))) * E := by
      apply Finset.sum_le_sum
      intro j hj
      let v := (u j : ℂ) * z
      have hv : ‖v‖ ≤ |u j| * r := by
        rw [show ‖v‖ = |u j| * ‖z‖ by simp [v, Complex.norm_real, Real.norm_eq_abs]]
        exact mul_le_mul_of_nonneg_left hz (abs_nonneg _)
      have hnv : ‖-v‖ ≤ |u j| * r := by simpa only [norm_neg] using hv
      change
        ‖(A j * Complex.exp v + B j * Complex.exp (-v)) - (A j * p v + B j * p (-v))‖ ≤
          ((‖A j‖ + ‖B j‖) * (|u j| ^ n / (n.factorial : ℝ))) * E
      rw [show (A j * Complex.exp v + B j * Complex.exp (-v)) - (A j * p v + B j * p (-v)) =
        A j * (Complex.exp v - p v) + B j * (Complex.exp (-v) - p (-v)) by ring,
        mul_assoc, add_mul]
      exact (norm_add_le _ _).trans (by
        rw [norm_mul, norm_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left (hTaylor v _ (abs_nonneg _) (hU j hj) hv)
          (norm_nonneg _)) (mul_le_mul_of_nonneg_left (hTaylor (-v) _ (abs_nonneg _) (hU j hj) hnv)
          (norm_nonneg _)))
    _ = (∑ j ∈ s, (‖A j‖ + ‖B j‖) * (|u j| ^ n / (n.factorial : ℝ))) * E :=
      (Finset.sum_mul _ _ _).symm
    _ ≤ M * E := mul_le_mul_of_nonneg_right hM hE

theorem centeredExponentialSum_error_le {ι : Type*} (s : Finset ι) (u : ι → ℝ) (A B : ι → ℂ)
    {L r M : ℝ} (hL : 0 ≤ L) (hU : ∀ j ∈ s, |u j| ≤ L)
    (hM : (∑ j ∈ s, (‖A j‖ + ‖B j‖)) ≤ M)
    (n : ℕ) (hcut : L * r / (n + 1 : ℕ) ≤ 1 / 2) {z : ℂ} (hz : ‖z‖ ≤ r) :
    ‖centeredExponentialSum s u A B z -
        ∑ k ∈ Finset.range n, centeredExponentialSumCoeff s u A B k * z ^ k‖ ≤
      M * (2 * (L * r) ^ n / (n.factorial : ℝ)) := by
  have hMoment : (∑ j ∈ s, (‖A j‖ + ‖B j‖) * (|u j| ^ n / (n.factorial : ℝ))) ≤
      M * (L ^ n / (n.factorial : ℝ)) := calc
    _ ≤ ∑ j ∈ s, (‖A j‖ + ‖B j‖) * (L ^ n / (n.factorial : ℝ)) := by
      apply Finset.sum_le_sum
      intro j hj
      gcongr
      exact hU j hj
    _ ≤ _ := by rw [← Finset.sum_mul]; gcongr
  exact (centeredExponentialSum_error_le_of_moment s u A B hL hU n hMoment hcut le_rfl hz).trans_eq
    (by rw [mul_pow]; ring)

#print axioms centeredExponentialSum_error_le_of_moment
#print axioms centeredExponentialSum_error_le

end

end FieldTarget
