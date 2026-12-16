import LiuAreaEven
import LiuAreaJet
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! The same finite even coefficients recover the ordinary reading
and its square-zero coefficient. The truncation may depend on the
observation point. All comparisons use the same input in both sums. -/
noncomputable section
namespace FieldTarget.AreaReview.Scale
open Complex Filter Topology Set StripCover
variable (K : Type) [Field K] [NumberField K]

/-- Weight each surviving term by its original degree. -/
def weighted (m : ℕ) (z : ℂ) : ℂ :=
  ∑ j ∈ Finset.range m, (2*(j:ℂ)) * (((z-1/2)^2)^j * (coefficients K).coeff (2*j))

theorem paired_diff (m : ℕ) : Differentiable ℂ (paired K m) := by
  unfold paired
  apply Differentiable.fun_sum
  intro j _
  fun_prop

private theorem degree_factor (p : ℕ) (a z : ℂ) :
    (z-1/2) * deriv (fun w : ℂ => (w-1/2)^p * a) z = (p:ℂ) * ((z-1/2)^p * a) := by
  have hd : HasDerivAt (fun w : ℂ => w-1/2) 1 z := (hasDerivAt_id' z).sub_const _
  rw [((hd.fun_pow p).mul_const a).deriv]
  cases p with
  | zero => simp
  | succ p => rw [Nat.succ_sub_one, pow_succ]; ring

theorem weighted_eq (m : ℕ) (z : ℂ) :
    weighted K m z = (jet (paired K m) z (z-1/2)).snd := by
  change _ = (z-1/2) * deriv (paired K m) z
  unfold paired weighted
  rw [deriv_fun_sum (A := fun j : ℕ => fun w : ℂ =>
      ((w-1/2)^2)^j * (coefficients K).coeff (2*j)) (fun _ _ => by fun_prop),
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [← pow_mul, degree_factor, Nat.cast_mul, Nat.cast_ofNat]

theorem paired_local :
    TendstoLocallyUniformlyOn (paired K) (mixedThetaEntireReading K) atTop right := by
  have ho : IsOpen right := isOpen_Ioo.preimage continuous_re
  apply (tendstoLocallyUniformlyOn_iff_forall_isCompact ho).mpr
  intro B hi hc
  obtain ⟨n,hn⟩ := captures hc hi
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro t ht
  obtain ⟨M,hM⟩ := paired_approx K n ht
  filter_upwards [eventually_ge_atTop M] with m hm z hz
  rw [dist_eq_norm]
  exact hM m hm z (hn n le_rfl hz)

theorem derivative_local :
    TendstoLocallyUniformlyOn (deriv ∘ paired K) (deriv (mixedThetaEntireReading K))
      atTop right :=
  (paired_local K).deriv (.of_forall fun m => (paired_diff K m).differentiableOn)
    (isOpen_Ioo.preimage continuous_re)

theorem weighted_limit {w : ℂ} (hw : w ∈ right) :
    Tendsto (fun m => weighted K m w) atTop
      (𝓝 ((w-1/2) * deriv (mixedThetaEntireReading K) w)) := by
  refine (((derivative_local K).tendsto_at hw).const_mul (w-1/2)).congr' ?_
  exact .of_forall fun m => (weighted_eq K m w).symm

/-- A field-dependent reading using only the finite sums at w.
The centre s is the point whose order we are measuring. -/
def finiteReading (m : ℕ) (s w : ℂ) : ℂ :=
  (w-s) * weighted K m w / ((w-1/2) * paired K m w)

theorem finite_limit {w : ℂ} (hw : w ∈ right) (h : mixedThetaEntireReading K w ≠ 0) (s : ℂ) :
    Tendsto (fun m => finiteReading K m s w) atTop (𝓝 (radial (mixedThetaEntireReading K) s w)) := by
  have hn : w-1/2 ≠ 0 := by
    apply sub_ne_zero.mpr
    intro he
    have hh : 1/2 < w.re := hw.1
    rw [he] at hh
    norm_num at hh
  have hp := ((weighted_limit K hw).const_mul (w-s)).div
    (((paired_local K).tendsto_at hw).const_mul (w-1/2)) (mul_ne_zero hn h)
  change Tendsto _ _ (𝓝 ((w-s)*deriv (mixedThetaEntireReading K) w / mixedThetaEntireReading K w))
  rw [mul_left_comm, mul_div_mul_left _ _ hn] at hp
  exact hp

end FieldTarget.AreaReview.Scale
end
