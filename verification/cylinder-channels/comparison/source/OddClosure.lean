import OddTraceRatio
import OddDottieProduct

/-!
# The product, the full moment sequence and the omitted real root

The limiting ratio is rational at each finite stage. The product
uses only the nonreal quartet representatives. Both recover the
original fixed point, and comparing them removes that point from
the identity altogether.
-/
namespace SuperZeta.Moments
open UnitSpectrum Spectrum RelativeSeries Filter Topology
open scoped ComplexConjugate
noncomputable section

theorem trace_interval {m : ℕ} (hm : 0 < m)
    {L U : ℝ} (hl : 0 ≤ L) (hu : 0 ≤ U)
    (hL : L^(2*m) * (trace m + cost m) ≤ 1)
    (hU : 1 ≤ U^(2*m) * (trace m - cost m)) :
    L ≤ dottie ∧ dottie ≤ U := by
  have hd := dottie_spec.1.1
  have hp : 0 < dottie^(2*m) := by positivity
  obtain ⟨ha,hb⟩ := abs_le.mp (trace_error hm)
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

theorem root_from_ratios :
    Tendsto (fun n => Real.sqrt (trace n / trace (n+1))) atTop (𝓝 dottie) := by
  simpa only [Real.sqrt_sq dottie_spec.1.1.le] using rational_ratio.sqrt

theorem trace_product :
    Tendsto (fun n => Real.sqrt (trace n / trace (n+1))) atTop
      (𝓝 (∏' n, dottieFactor n)) := by
  rw [hasProd_dottie.tprod_eq]
  exact root_from_ratios

theorem product_moments {m : ℕ} (hm : 0 < m) :
    (((∏' n, dottieFactor n):ℝ):ℂ)⁻¹^(2*m) + ∑' n, nonreal m n =
      (traceCoeff 1 (m-1):ℂ) := by
  rw [hasProd_dottie.tprod_eq,inv_pow,(trace_pairs hm).tsum_eq,add_sub_cancel]

theorem first_balance :
    ((∏' n, dottieFactor n)^2)⁻¹ + ∑' n, (nonreal 1 n).re = 2 := by
  have h := Complex.hasSum_re (trace_pairs (show 0 < 1 by omega))
  rw [h.tsum_eq,hasProd_dottie.tprod_eq]
  norm_num [first_four_unit_coupling_traces.1, ← Complex.ofReal_pow, ← Complex.ofReal_inv]

end
end SuperZeta.Moments
#print axioms SuperZeta.Moments.trace_interval
#print axioms SuperZeta.Moments.root_from_ratios
#print axioms SuperZeta.Moments.trace_product
#print axioms SuperZeta.Moments.product_moments
#print axioms SuperZeta.Moments.first_balance
