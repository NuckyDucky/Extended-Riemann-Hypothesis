import LiuRingPaint
import LiuAverageGaussian

/-! A uniform diagonal estimate. No distribution of split primes is assumed.
The square is taken after decoding the dual tags to real numbers. -/
noncomputable section
namespace FieldTarget.RingPaint
open Real Finset Filter Topology NumberField LiuAverage LiuDifference LiuPrime
open scoped Classical

def small (δ T : ℝ) := exp ((-1/2+δ)*T)

theorem small_le {δ T : ℝ} (hd : 0 < δ) (ht : 0 < T) : small δ T ≤ tolerance δ T := by
  unfold small tolerance
  exact Real.exp_le_exp.mpr (by nlinarith)

theorem atom {δ T : ℝ} (hd : 0 < δ) (hδ : δ ≤ 1/16)
    (ht : 100 ≤ δ^2/10^12*T) {i : ℕ} (hi : (i:ℝ)/T ≤ δ*T)
    {P : Finset Nat.Primes} (hs : support δ T i P)
    {p : Nat.Primes} (hp : p ∈ P) :
    0 ≤ term δ T i p ∧ term δ T i p ≤ small δ T ^ 2 := by
  have hT : 0 < T := pos_of_mul_pos_right (by linarith : 0 < δ^2/10^12*T)
    (by positivity)
  have h₁ : (1:ℝ) ≤ p.val := by exact_mod_cast p.property.one_lt.le
  have h₂ : (0:ℝ) < p.val := by linarith
  have hlog := log_nonneg h₁
  have hl := abs_le.mp ((hs p).mp hp)
  have hz : 0 ≤ (i:ℝ)/T := by positivity
  have hb : 0 < δ*T := mul_pos hd hT
  have hl' : (1-3*δ/2)*T ≤ log p.val := by linarith [hl.1]
  have hu : log p.val ≤ 2*T := by linarith [hl.2, mul_le_mul_of_nonneg_right hδ hT.le]
  have hh : 2*T ≤ Real.exp (δ*T/2) := by
    have ha : 2*T ≤ (δ*T/4)^2 := by
      linarith [mul_le_mul_of_nonneg_right ht hT.le]
    have he : δ*T/4 ≤ Real.exp (δ*T/4) := by linarith [add_one_le_exp (δ*T/4)]
    calc
      _ ≤ (δ*T/4)^2 := ha
      _ ≤ Real.exp (δ*T/4)^2 := by gcongr
      _ = _ := by rw [sq,← Real.exp_add]; ring_nf
  have hg (u : ℝ) : gaussian (δ^2/10^12*T) u ≤ 1 := by
    have hden : 1 ≤ √(2*π*(δ^2/10^12*T)) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      linarith [mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ 2*π),pi_gt_three]
    rw [gaussian,div_le_iff₀ (by linarith : 0 < √(2*π*(δ^2/10^12*T))),one_mul]
    exact le_trans (exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sq_nonneg _)) (by positivity))) hden
  have hn : (0:ℝ) ≤ p.val-1 := by linarith
  constructor
  · unfold term gaussian; positivity
  unfold term
  calc
    _ ≤ ((p.val:ℝ)-1) / p.val^2 * log p.val * 1 :=
      mul_le_mul_of_nonneg_left (hg _) (by positivity)
    _ ≤ (1/(p.val:ℝ)) * exp (δ*T/2) := by
      rw [mul_one]
      have h : ((p.val:ℝ)-1)/p.val^2 ≤ 1/(p.val:ℝ) := by field_simp; linarith
      exact mul_le_mul h (hu.trans hh) hlog (by positivity)
    _ = exp (-log p.val + δ*T/2) := by rw [exp_add,exp_neg,exp_log h₂,one_div]
    _ ≤ small δ T ^ 2 := by rw [small,sq,← exp_add,Real.exp_le_exp]; linarith

/-- Uniform across the whole mesh. The multiplier may be chosen separately
at every prime, including the observed split label. -/
theorem diagonal {δ T : ℝ} (hd : 0 < δ) (hδ : δ ≤ 1/16)
    (ht : 100 ≤ δ^2/10^12*T) {i : ℕ} (hi : (i:ℝ)/T ≤ δ*T)
    {P : Finset Nat.Primes} (hs : support δ T i P)
    (f : Nat.Primes → ℝ) (hf : ∀ p ∈ P, |f p| ≤ 1) :
    ∑ p ∈ P, (term δ T i p * f p)^2 ≤ 2 * small δ T ^ 2 := by
  have hT : 0 < T := pos_of_mul_pos_right (by linarith : 0 < δ^2/10^12*T) (by positivity)
  have ha : fluctuation δ T ≤ 1 := by
    have hden : 4 ≤ √(2*π*(δ^2/10^12*T)) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      linarith [mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ 2*π),pi_gt_three]
    rw [fluctuation,div_le_iff₀ (by linarith : 0 < √(2*π*(δ^2/10^12*T))),one_mul]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
  have hb : total P (term δ T i) ≤ 2 := by linarith [total_upper hd hδ hT hi hs]
  calc
    _ ≤ ∑ p ∈ P, term δ T i p * small δ T^2 := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨h₁,h₂⟩ := atom hd hδ ht hi hs hp
      have h₃ : (f p)^2 ≤ 1 := by
        simpa using pow_le_pow_left₀ (abs_nonneg (f p)) (hf p hp) 2
      rw [mul_pow]
      exact (mul_le_of_le_one_right (sq_nonneg _) h₃).trans (by
        rw [sq (term δ T i p)];exact mul_le_mul_of_nonneg_left h₂ h₁)
    _ = total P (term δ T i) * small δ T^2 := (sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hb (sq_nonneg _)

end FieldTarget.RingPaint
end
#print axioms FieldTarget.RingPaint.diagonal
