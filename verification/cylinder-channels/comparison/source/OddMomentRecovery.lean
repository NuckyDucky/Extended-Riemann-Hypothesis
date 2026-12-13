import OddNewtonConvolution
import OddMomentTail

/-!
# Recovering the omitted real term at every positive integer

I subtract the first N conjugate-pair contributions from the rational
trace. The interval for the remaining reciprocal power gives a test of
any candidate rational endpoints for the real root.
-/
namespace SuperZeta.Moments
open UnitSpectrum Spectrum RelativeSeries Finset
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 350000

def nonreal (m n : ℕ) : ℂ := ((node n)⁻¹)^m + ((conj (node n))⁻¹)^m
def powerEstimate (m N : ℕ) : ℝ :=
  (traceCoeff 1 (m-1):ℝ) - ∑ n ∈ range N, (nonreal m n).re
def remainderBound (m N : ℕ) : ℝ := 2 / ((2*(m:ℝ)-1)*(N:ℝ)^(2*m-1))

private theorem split_family (f : Unit ⊕ (ℕ ⊕ ℕ) → ℂ) {a : ℂ} (h : HasSum f a) :
    HasSum (fun n => f (.inr (.inl n)) + f (.inr (.inr n))) (a - f (.inl ())) := by
  have hp := (h.summable.comp_injective Sum.inr_injective).comp_injective Sum.inl_injective
  have hc := (h.summable.comp_injective Sum.inr_injective).comp_injective Sum.inr_injective
  have he := HasSum.sum (f:=f) (hasSum_unique (f ∘ Sum.inl))
    (HasSum.sum (f:=f ∘ Sum.inr) hp.hasSum hc.hasSum)
  have ha := he.unique h
  rw [← ha]
  simp only [Function.comp_apply,add_sub_cancel_left]
  exact hp.hasSum.add hc.hasSum

theorem trace_pairs {m : ℕ} (hm : 0 < m) :
    HasSum (nonreal m)
      ((traceCoeff 1 (m-1):ℂ) - ((dottie:ℂ)^(2*m))⁻¹) := by
  have h := trace_moment (m-1)
  rw [Nat.sub_add_cancel hm] at h
  have hs := split_family _ h
  rw [show ((dottie:ℂ)^(2*m))⁻¹ = (squaredRoot (.inl ()))⁻¹ ^ m by
    change _ = (((dottie^2:ℝ):ℂ)⁻¹)^m
    rw [Complex.ofReal_pow,inv_pow,pow_mul]]
  exact hs

theorem power_enclosure {m N : ℕ} (hm : 0 < m) (hN : 0 < N) :
    |powerEstimate m N - (dottie^(2*m))⁻¹| ≤ remainderBound m N := by
  have h := trace_pairs hm
  have he := (h.summable.sum_add_tsum_nat_add N).trans h.tsum_eq
  have hs := congrArg Complex.re he
  simp only [Complex.add_re,Complex.re_sum,Complex.sub_re,
    ← Complex.ofReal_pow,← Complex.ofReal_inv,Complex.ofReal_re,Complex.ratCast_re] at hs
  have hid : powerEstimate m N - (dottie^(2*m))⁻¹ =
      (∑' j, nonreal m (j+N)).re := by
    unfold powerEstimate
    linarith only [hs]
  rw [hid]
  exact (Complex.abs_re_le_norm _).trans (moment_tail hm hN)

theorem recover_interval {m N : ℕ} (hm : 0 < m) (hN : 0 < N)
    {L U : ℝ} (hl : 0 ≤ L) (hu : 0 ≤ U)
    (hL : L^(2*m) * (powerEstimate m N + remainderBound m N) ≤ 1)
    (hU : 1 ≤ U^(2*m) * (powerEstimate m N - remainderBound m N)) :
    L ≤ dottie ∧ dottie ≤ U := by
  have hd := dottie_spec.1.1
  have hp : 0 < dottie^(2*m) := by positivity
  obtain ⟨ha,hb⟩ := abs_le.mp (power_enclosure hm hN)
  have h₁ : L^(2*m) ≤ dottie^(2*m) := by
    rw [← div_le_one hp,div_eq_mul_inv]
    exact (mul_le_mul_of_nonneg_left (by linarith only [ha]) (pow_nonneg hl _)).trans hL
  have h₂ : dottie^(2*m) ≤ U^(2*m) := by
    rw [← one_le_div hp,div_eq_mul_inv]
    exact hU.trans (mul_le_mul_of_nonneg_left (by linarith only [hb]) (pow_nonneg hu _))
  constructor
  · by_contra! hlt
    exact (pow_lt_pow_left₀ hlt hd.le (by omega : 2*m ≠ 0)).not_ge h₁
  · by_contra! hlt
    exact (pow_lt_pow_left₀ hlt hu (by omega : 2*m ≠ 0)).not_ge h₂

end
end SuperZeta.Moments
#print axioms SuperZeta.Moments.trace_pairs
#print axioms SuperZeta.Moments.power_enclosure
#print axioms SuperZeta.Moments.recover_interval
