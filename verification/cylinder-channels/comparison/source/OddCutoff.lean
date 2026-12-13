import OddHalfBracket
import OddFinitePart

/-!
# What direct truncation of the uncorrected roots measures at 1/2

The dyadic band tends to twice log(2) times the residue. Subtracting
a logarithm from the prefix recovers the finite part, with the factor
π in the cutoff chosen to match the Laurent coordinate.
-/
namespace SuperZeta.RelativeSeries
open UnitSpectrum OddScale RootBounds Filter Topology Finset
noncomputable section
local notation "P" => Real.pi
local notation "G" => Real.eulerMascheroniConstant

def rawPair (n : ℕ) : ℝ := let t := levelHeight n; 2 * (x t / ((x t)^2 + t^2))
def rawPrefix (N : ℕ) : ℝ := dottie⁻¹ + ∑ n ∈ range N, rawPair n

theorem correction_real :
    Reference.entireCorrection 1 (1/2) = ((Reference.entireCorrection 1 (1/2)).re : ℂ) := by
  rw [← relative_eq (by norm_num : 0 < (1/2:ℂ).re), relative,real_half]
  simp_rw [reciprocal_pair]
  rw [← Complex.ofReal_tsum,← Complex.ofReal_add,Complex.ofReal_re]

theorem prefix_formula (N : ℕ) :
    rawPrefix N = halfApprox N +
      2/P * (2 * (harmonic (2*N) : ℝ) - (harmonic N : ℝ)) := by
  unfold rawPrefix halfApprox
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ,← add_assoc,ih,
      show 2 * (n+1) = (2*n+1)+1 by omega,harmonic_succ,harmonic_succ,harmonic_succ]
    push_cast
    have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
    have he : 2*(n:ℝ)+1+1 = 2*(n+1) := by ring
    have hpos : 0 < (n:ℝ)+1/2 := by positivity
    have hh : 2*(n:ℝ)+1 = 2*(n+1/2) := by ring
    unfold rawPair deficit position
    rw [he,hh]
    simp only [mul_inv_rev]
    ring

private theorem double_top : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
  tendsto_atTop_mono (fun n => by change n ≤ 2*n; omega) tendsto_id

theorem halfApprox_limit :
    Tendsto halfApprox atTop (𝓝 (Reference.entireCorrection 1 (1/2)).re) := by
  unfold halfApprox
  simpa only [sub_sub_cancel] using
    (deficit_sum.tendsto_sum_nat.const_sub dottie⁻¹)

def rootConstant := (Reference.entireCorrection 1 (1/2)).re + 2/P * (G + 2*Real.log 2)

theorem log_prefix :
    Tendsto (fun N : ℕ => rawPrefix N - 2/P * Real.log N) atTop (𝓝 rootConstant) := by
  have h := Real.tendsto_harmonic_sub_log
  have ht := halfApprox_limit.add
    ((((h.comp double_top).const_mul 2).sub h).add_const (2*Real.log 2) |>.const_mul (2/P))
  rw [show 2*G-G = G by ring] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  simp only [Function.comp_apply,Nat.cast_mul,Nat.cast_ofNat,prefix_formula]
  rw [Real.log_mul (by norm_num) (by positivity)]
  ring

theorem dyadic_mass :
    Tendsto (fun N : ℕ => rawPrefix (2*N) - rawPrefix N)
      atTop (𝓝 (2 * Real.log 2 / P)) := by
  have h := ((log_prefix.comp double_top).sub log_prefix).add_const (2 * Real.log 2 / P)
  rw [sub_self,zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  simp only [Function.comp_apply,Nat.cast_mul,Nat.cast_ofNat]
  rw [Real.log_mul (by norm_num) (by positivity)]
  ring

theorem residue_from_pairs :
    Tendsto (fun N : ℕ => (∑ n ∈ Ico N (2*N), rawPair n) / (2*Real.log 2))
      atTop (𝓝 P⁻¹) := by
  have ht := dyadic_mass.div_const (2*Real.log 2)
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [show 2*Real.log 2/P/(2*Real.log 2) = P⁻¹ by field_simp] at ht
  refine ht.congr (fun N => ?_)
  rw [sum_Ico_eq_sub _ (by omega),rawPrefix,rawPrefix]
  ring

theorem laurent_constant_from_prefix :
    Tendsto (fun N : ℕ => ((rawPrefix N - 2/P * Real.log (P*N) : ℝ) : ℂ))
      atTop (𝓝 (finiteTerm + Reference.entireCorrection 1 (1/2))) := by
  have h := Complex.continuous_ofReal.continuousAt.tendsto.comp
    (log_prefix.sub_const (2/P*Real.log P))
  have he : ((rootConstant - 2/P*Real.log P : ℝ):ℂ) =
      finiteTerm + Reference.entireCorrection 1 (1/2) := by
    unfold rootConstant finiteTerm
    push_cast
    rw [← correction_real,Complex.ofReal_log (by norm_num : (0:ℝ) ≤ 2),
      Complex.ofReal_log Real.pi_pos.le]
    norm_num
    ring
  rw [← he]
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with N hN
  simp only [Function.comp_apply]
  rw [Real.log_mul Real.pi_ne_zero (by positivity)]
  push_cast
  ring

end
end SuperZeta.RelativeSeries
#print axioms SuperZeta.RelativeSeries.correction_real
#print axioms SuperZeta.RelativeSeries.prefix_formula
#print axioms SuperZeta.RelativeSeries.halfApprox_limit
#print axioms SuperZeta.RelativeSeries.log_prefix
#print axioms SuperZeta.RelativeSeries.dyadic_mass
#print axioms SuperZeta.RelativeSeries.residue_from_pairs
#print axioms SuperZeta.RelativeSeries.laurent_constant_from_prefix
