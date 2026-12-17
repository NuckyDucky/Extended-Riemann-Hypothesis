import LiuAverageParityIntegral

/-! Start with the actual parity jumps. A single scaling of the two
successive indices puts them on the two squared reference grids. -/
noncomputable section
namespace FieldTarget.LiuAverage
open Filter Topology Finset

def parityScale (w : ℂ) : ℂ := Complex.exp (-w * (Real.log (Real.pi/2) : ℂ))

def parityPoint (n : ℕ) : ℂ := (((Real.pi/2) * ((n:ℝ)+1))^2 : ℝ)

theorem parityScale_ne (w : ℂ) : parityScale w ≠ 0 := Complex.exp_ne_zero _

theorem parityPoint_pow (w : ℂ) (n : ℕ) :
    parityPoint n ^ (-(w/2)) = parityScale w * Complex.exp (-w * parityCut n) := by
  have h : (0:ℝ) < (Real.pi/2) * ((n:ℝ)+1) := by positivity
  rw [parityPoint,Complex.cpow_def_of_ne_zero
      (Complex.ofReal_ne_zero.mpr (pow_pos h 2).ne'),
    ← Complex.ofReal_log (pow_pos h 2).le,Real.log_pow,Real.log_mul
      (by positivity) (by positivity),parityScale,parityCut,← Complex.exp_add]
  push_cast
  congr 1
  ring

theorem parityPoint_pair (w : ℂ) (n : ℕ) :
    2 * (parityPoint (2*n) ^ (-(w/2)) - parityPoint (2*n+1) ^ (-(w/2))) =
      2 * parityScale w * parityPair w n := by
  rw [parityPoint_pow,parityPoint_pow,parityPair]
  ring

theorem parityPoint_sum {w : ℂ} (hw : 0 < w.re) (N : ℕ) :
    (∑ n ∈ range N,
      2 * (parityPoint (2*n) ^ (-(w/2)) - parityPoint (2*n+1) ^ (-(w/2)))) =
    2 * parityScale w * (w * ∫ x in 0..parityCut (2*N), parityIntegrand w x) := by
  simp_rw [parityPoint_pair,← Finset.mul_sum,parity_prefix hw]

theorem parityPoint_limit {w : ℂ} (hw : 0 < w.re) :
    Tendsto (fun N => ∑ n ∈ range N,
      2 * (parityPoint (2*n) ^ (-(w/2)) - parityPoint (2*n+1) ^ (-(w/2))))
      atTop (𝓝 (2 * parityScale w * (w * parityIntegral w))) := by
  simp_rw [parityPoint_pair,← Finset.mul_sum]
  exact tendsto_const_nhds.mul (parity_limit hw)

theorem log_two_ne : (Real.log 2:ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.log_pos (by norm_num : (1:ℝ)<2)).ne'

theorem liuTransform_mul (w : ℂ) :
    (Real.log 2:ℂ) * liuTransform (w-1) = parityIntegral w := by
  rw [liuTransform_eq,mul_div_cancel₀ _ log_two_ne]

end FieldTarget.LiuAverage
end

#print axioms FieldTarget.LiuAverage.parityPoint_sum
#print axioms FieldTarget.LiuAverage.parityPoint_limit
#print axioms FieldTarget.LiuAverage.liuTransform_mul
