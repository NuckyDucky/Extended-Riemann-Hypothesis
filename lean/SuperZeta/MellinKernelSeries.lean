import SuperZeta.Reference
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Positive series for the actual unit-coupling relative log determinant. -/
noncomputable section
namespace SuperZeta.MellinKernelSeries
open Finset

private theorem cosh_lower (x : ℝ) : 1 + x^2 / 2 ≤ Real.cosh x := by
  have h := (Real.hasSum_cosh x).summable.sum_le_tsum (range 2)
    (fun n _ => show 0 ≤ x^(2*n) / (2*n).factorial by
      rw [pow_mul]; positivity)
  rw [(Real.hasSum_cosh x).tsum_eq] at h
  norm_num [Finset.sum_range_succ] at h ⊢
  linarith

/-- At every point on the integration ray, the coupling adds at most half
the reference determinant, as a ratio. -/
theorem coupling_le_half (x : ℝ) : (x / Real.cosh x)^2 ≤ 1/2 := by
  have h := cosh_lower x
  have h2 := mul_self_le_mul_self (by positivity : 0 ≤ 1 + x^2/2) h
  rw [div_pow, div_le_iff₀ (by positivity : 0 < (Real.cosh x)^2)]
  nlinarith [sq_nonneg (x^2-2)]

def coefficient (a : ℝ) (k : ℕ) : ℝ :=
  2 * (1 / (2 * (k : ℝ) + 1)) * (a / (a + 2)) ^ (2*k + 1)

theorem kernel_hasSum (x : ℝ) :
    HasSum (coefficient ((x / Real.cosh x)^2)) (Reference.logKernel 1 x).re := by
  change HasSum (fun k => coefficient ((x / Real.cosh x)^2) k) _
  simpa [coefficient, Reference.logKernel] using
    Real.hasSum_log_one_add (sq_nonneg (x / Real.cosh x))

private theorem shifted (a : ℝ) (ha : 0 ≤ a) (hb : a ≤ 1/2) (n k : ℕ) :
    coefficient a (k+n) ≤ (1/25 : ℝ)^n * coefficient a k := by
  let y := a/(a+2)
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have hy' : y ≤ 1/5 := by dsimp [y]; rw [div_le_iff₀ (by linarith)]; linarith
  have hsq : y^2 ≤ 1/25 := by nlinarith [mul_self_le_mul_self hy hy']
  have hw : 1/(2*((k+n : ℕ) : ℝ)+1) ≤ 1/(2*(k : ℝ)+1) := by
    apply one_div_le_one_div_of_le (by positivity)
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hex : 2*(k+n)+1 = (2*k+1)+2*n := by omega
  change 2 * _ * y^_ ≤ _ * (2 * _ * y^_)
  rw [hex, pow_add, pow_mul]
  calc
    _ ≤ (2 * (1/(2*(k : ℝ)+1))) * (y^(2*k+1) * (1/25 : ℝ)^n) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hw (by norm_num))
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg y) hsq n) (pow_nonneg hy _))
        (by positivity) (by positivity)
    _ = _ := by ring

/-- N positive terms leave at most 25⁻ᴺ of the full logarithm. The same
relative error applies after integration against any nonnegative weight. -/
theorem kernel_tail (x : ℝ) (N : ℕ) :
    let a := (x / Real.cosh x)^2
    let L := (Reference.logKernel 1 x).re
    0 ≤ L - ∑ k ∈ range N, coefficient a k ∧
      L - ∑ k ∈ range N, coefficient a k ≤ (1/25 : ℝ)^N * L := by
  dsimp only
  let a := (x / Real.cosh x)^2
  have ha : 0 ≤ a := sq_nonneg _
  have h := kernel_hasSum x
  change HasSum (coefficient a) _ at h
  have ht := (hasSum_nat_add_iff' N).mpr h
  have hm := h.mul_left ((1/25 : ℝ)^N)
  rw [← ht.tsum_eq]
  constructor
  · exact tsum_nonneg fun k => by unfold coefficient; positivity
  · rw [← hm.tsum_eq]
    exact ht.summable.tsum_le_tsum (fun k => shifted a ha (coupling_le_half x) N k) hm.summable

#print axioms coupling_le_half
#print axioms kernel_hasSum
#print axioms kernel_tail

end SuperZeta.MellinKernelSeries
