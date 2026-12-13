import OddMomentRecovery

/-!
# Recovery from rational coefficients alone

The real root is the unique smallest modulus represented in the
determinant. I bound the full nonreal part by a geometric sequence
using only the starting position of each quartet.
-/
namespace SuperZeta.Moments
open UnitSpectrum Spectrum RelativeSeries RootBounds Filter Topology Finset
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 500000

def trace (m : ℕ) : ℝ := (traceCoeff 1 (m-1):ℝ)
def cost (m : ℕ) : ℝ := 4 * (4/9:ℝ)^m

private theorem stronger_radius (n : ℕ) :
    (3/2) * ((n:ℝ)+1) ≤ ‖u (levelHeight n)‖ := by
  have h : 3 * ((n:ℝ)+1/2) ≤ position n :=
    mul_le_mul_of_nonneg_right Real.pi_gt_three.le (by positivity)
  exact ((le_trans (by linarith [Nat.cast_nonneg (α:=ℝ) n]) h).trans
    (level_coordinates n).2.1).trans (Complex.re_le_norm (u (levelHeight n)))

private theorem pair_cost {m : ℕ} (hm : 0 < m) (n : ℕ) :
    ‖nonreal m n‖ ≤ cost m/((n:ℝ)+1) - cost m/((n:ℝ)+2) := by
  have hn : 1 ≤ (n:ℝ)+1 := by simp
  have hp : 0 < (n:ℝ)+1 := by positivity
  apply (norm_add_le _ _).trans
  simp only [norm_pow,norm_inv,Complex.norm_conj,node,inv_pow,← pow_mul]
  rw [← two_mul,← div_eq_mul_inv]
  calc
    _ ≤ 2 / ((3/2 * ((n:ℝ)+1))^(2*m)) := by
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_left₀ (by positivity) (stronger_radius n) _)
    _ = 2*(4/9:ℝ)^m / ((n:ℝ)+1)^(2*m) := by
      rw [mul_pow,pow_mul,div_mul_eq_div_div,div_eq_mul_inv 2,← inv_pow]
      norm_num
    _ ≤ 2*(4/9:ℝ)^m / ((n:ℝ)+1)^2 := by
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_right₀ hn (by omega))
    _ ≤ _ := by
      unfold cost
      field_simp
      nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (show 0 ≤ (4/9:ℝ)^m by positivity)]

theorem trace_error {m : ℕ} (hm : 0 < m) :
    |trace m - (dottie^(2*m))⁻¹| ≤ cost m := by
  have h := trace_pairs hm
  have hs : ∀ k : ℕ, ∑ j ∈ range k, ‖nonreal m j‖ ≤ cost m := by
    intro k
    let B := fun j : ℕ => cost m / ((j:ℝ)+1)
    calc
      _ ≤ ∑ j ∈ range k, (B j - B (j+1)) := by
        apply sum_le_sum
        intro j _
        simpa only [B,Nat.cast_succ,add_assoc,one_add_one_eq_two] using pair_cost hm j
      _ = B 0 - B k := sum_range_sub' B k
      _ ≤ cost m := by
        have hb : 0 ≤ B k := by unfold B cost; positivity
        simpa only [B,Nat.cast_zero,zero_add,div_one] using sub_le_self (B 0) hb
  have hnorm := summable_of_sum_range_le (fun j => norm_nonneg (nonreal m j)) hs
  have he := (Complex.abs_re_le_norm _).trans
    ((norm_tsum_le_tsum_norm hnorm).trans (hnorm.tsum_le_of_sum_range_le hs))
  rw [h.tsum_eq] at he
  simpa only [trace,Complex.sub_re,← Complex.ofReal_pow,← Complex.ofReal_inv,
    Complex.ofReal_re,Complex.ratCast_re] using he

theorem scaled_limit :
    Tendsto (fun m => trace m * dottie^(2*m)) atTop (𝓝 1) := by
  have hg : Tendsto cost atTop (𝓝 0) := by
    unfold cost
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 4/9)
        (by norm_num)).const_mul 4
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hg
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hd := dottie_spec.1.1
  have hd1 : dottie ≤ 1 := dottie_spec.2.le.trans (Real.cos_le_one _)
  rw [show trace m * dottie^(2*m) - 1 = (trace m - (dottie^(2*m))⁻¹) * dottie^(2*m)
    by rw [sub_mul,inv_mul_cancel₀ (by positivity)],Real.norm_eq_abs,abs_mul,abs_of_pos
      (by positivity : 0 < dottie^(2*m))]
  exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hd.le hd1)).trans (trace_error hm)

theorem rational_ratio :
    Tendsto (fun m => trace m / trace (m+1)) atTop (𝓝 (dottie^2)) := by
  have h := (scaled_limit.div (scaled_limit.comp (tendsto_add_atTop_nat 1))
    one_ne_zero).mul_const (dottie^2)
  rw [div_one,one_mul] at h
  have hd := dottie_spec.1.1
  refine h.congr (fun m => ?_)
  simp only [Pi.div_apply,Function.comp_apply,mul_add,mul_one,pow_add]
  rw [← mul_assoc (trace (m+1))]
  field_simp

end
end SuperZeta.Moments
#print axioms SuperZeta.Moments.trace_error
#print axioms SuperZeta.Moments.scaled_limit
#print axioms SuperZeta.Moments.rational_ratio
