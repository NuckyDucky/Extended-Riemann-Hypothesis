import PrimeHornDottieDepth
import PrimeHornOutsideIn
import Mathlib.Analysis.Calculus.MeanValue

/-! Antipodal boundary scores, a fixed-reference obstruction on the Dottie
geometry, and the exact exponent measured by the smaller prime volume. -/
namespace PrimeHorn

open ArtinPrimitiveRootsConjecture Complex FieldTarget Metric
open SuperZeta.StirlingCorrection
open scoped ComplexConjugate

noncomputable section

def pairedPaintFloor (a b : ℝ) : ℝ := (a + b - |a - b|) / 2

theorem pairedPaintFloor_eq_min (a b : ℝ) : pairedPaintFloor a b = min a b := by
  unfold pairedPaintFloor
  rcases le_total a b with hab | hba
  · rw [abs_of_nonpos (sub_nonpos.mpr hab), min_eq_left hab]
    ring
  · rw [abs_of_nonneg (sub_nonneg.mpr hba), min_eq_right hba]
    ring

private theorem rotateByNegI_im (z : ℂ) : (-Complex.I * z).im = -z.re := by
  simp [Complex.mul_im]

theorem sextic_boundary_of_factored_paired_paint {n : ℕ} {T b : ℝ}
    (P : ℂ → ℂ) (c : ℂ) (hb : 0 < b)
    (hP : DifferentiableOn ℂ P (closedBall (dottieScaledRightCenter T n) (dottieScaledRadius n)))
    (hnz : ∀ z ∈ closedBall (dottieScaledRightCenter T n) (dottieScaledRadius n), P z ≠ 0)
    (hPair : ∀ z ∈ sphere (dottieScaledRightCenter T n) (dottieScaledRadius n),
      b ≤ pairedPaintFloor (conj c * (sexticClassSquare z / P z)).re
        (conj c * (sexticClassSquare (2 * dottieScaledRightCenter T n - z) /
          P (2 * dottieScaledRightCenter T n - z))).re) :
    HasSexticDottieBoundary n T := by
  refine ⟨fun z => (-Complex.I * conj c) / P z,
    (differentiableOn_const _).div hP hnz, b, hb, ?_⟩
  intro z hz
  have h := hPair z hz
  rw [pairedPaintFloor_eq_min] at h
  rw [div_mul_eq_mul_div, mul_div_assoc, mul_assoc, rotateByNegI_im]
  exact neg_le_neg (h.trans (min_le_left _ _))

theorem sextic_boundary_of_paired_paint {n : ℕ} {T b : ℝ}
    (c : ℂ) (hb : 0 < b)
    (hPair : ∀ z ∈ sphere (dottieScaledRightCenter T n) (dottieScaledRadius n),
      b ≤ pairedPaintFloor (conj c * sexticClassSquare z).re
        (conj c * sexticClassSquare (2 * dottieScaledRightCenter T n - z)).re) :
    HasSexticDottieBoundary n T := by
  apply sextic_boundary_of_factored_paired_paint (fun _ => 1) c hb
    (differentiableOn_const _) (fun _ _ => one_ne_zero)
  simpa only [div_one] using hPair

theorem sextic_full_circle_error_of_derivative {n : ℕ} {T K : ℝ}
    (hK : 0 ≤ K)
    (hDeriv : ∀ z ∈ closedBall (dottieScaledRightCenter T n) (dottieScaledRadius n),
      ‖deriv sexticClassSquare z‖ ≤ K)
    (hSmall : K * dottieScaledRadius n < ‖sexticClassSquare (dottieScaledRightCenter T n)‖) :
    HasSexticDottieBoundary n T := by
  have hRadius : 0 ≤ dottieScaledRadius n :=
    mul_nonneg (by norm_num) (dottieRingScale_pos n).le
  refine sextic_boundary_of_conjugate_reference _ (mul_nonneg hK hRadius) hSmall ?_
  intro z hz
  have hLip := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun x _ => (discriminant23CharacterFold_differentiable.pow 2).differentiableAt (x := x))
    hDeriv (convex_closedBall _ _) (mem_closedBall_self hRadius) (sphere_subset_closedBall hz)
  have hDist : ‖z - dottieScaledRightCenter T n‖ = dottieScaledRadius n :=
    (dist_eq_norm _ _).symm.trans (mem_sphere.mp hz)
  simpa only [Pi.pow_apply, hDist, sexticClassSquare] using hLip

theorem sextic_boundary_iff_nonzero_on_closed_disk (n : ℕ) (T : ℝ) :
    HasSexticDottieBoundary n T ↔ ∀ z ∈
      closedBall (dottieScaledRightCenter T n) (dottieScaledRadius n),
        discriminant23CharacterFold z ≠ 0 := by
  refine ⟨fun h _ hz => sextic_boundary_excludes_disk h hz, ?_⟩
  intro h
  have hnz z hz : sexticClassSquare z ≠ 0 := pow_ne_zero 2 (h z hz)
  refine ⟨fun z => -Complex.I / sexticClassSquare z, ?_, 1, one_pos, ?_⟩
  · exact (differentiableOn_const _).div
      (discriminant23CharacterFold_differentiable.pow 2).differentiableOn hnz
  · intro z hz
    rw [div_mul_cancel₀ _ (hnz z (sphere_subset_closedBall hz))]
    simp

theorem exists_dottieDepthGap_lt {κ : ℝ} (hκ : 0 < κ) :
    ∃ n, dottieDepthGap n < κ := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < 128 * κ by positivity)
    (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨n, ?_⟩
  unfold dottieDepthGap dottieRingScale
  linarith

/-- The all-depth, all-height certificate problem is equivalent to the
class factor's critical-line assertion. Counting is absent from both sides. -/
theorem sextic_all_dottie_boundaries_iff_class_zeros_on_line :
    (∀ n T, HasSexticDottieBoundary n T) ↔ StripZerosOnLine discriminant23CharacterFold := by
  constructor
  · intro h
    have hRight (w : ℂ) (hl : 1 / 2 < w.re) (hu : w.re < 1) :
        discriminant23CharacterFold w ≠ 0 := by
      by_cases he : 7 / 8 < w.re
      · exact discriminant23_character_ne_zero_above_seven_eighths he hu
      · obtain ⟨n, hn⟩ := exists_dottieDepthGap_lt (sub_pos.mpr hl)
        obtain ⟨j, _, hj⟩ := dottie_levels_through_cover n hn.le (by linarith [le_of_not_gt he])
        exact sextic_boundary_excludes_disk (h j (w.im + 1 / 512)) hj
    intro w h0 h1 hz
    rcases lt_trichotomy w.re (1 / 2 : ℝ) with hl | he | hr
    · have hReflect : (1 - conj w).re = 1 - w.re := by simp
      have hz' : discriminant23CharacterFold (1 - conj w) = 0 := by
        rw [discriminant23_characterFold_same_height_reflection, hz, map_zero]
      exact (hRight (1 - conj w) (by rw [hReflect]; linarith)
        (by rw [hReflect]; linarith) hz').elim
    · exact he
    · exact (hRight w hr h1 hz).elim
  · intro h n T
    apply (sextic_boundary_iff_nonzero_on_closed_disk n T).mpr
    intro z hz hzero
    obtain ⟨hlo, hhi⟩ := dottieScaledRightDisk_strip hz
    exact hlo.ne' (h z (by linarith) hhi hzero)

/-- The moving conjugate gives the desired boundary sign even for a function
with an interior zero. Its pointwise sign alone cannot certify the disk. -/
theorem moving_conjugate_square_example :
    ((0 : ℂ)^2 = 0) ∧ ∀ z : ℂ, ‖z‖ = 1 →
      ((-Complex.I * conj (z ^ 2)) * z ^ 2).im = -1 := by
  refine ⟨by simp, fun z hz => ?_⟩
  rw [mul_assoc, rotateByNegI_im, mul_comm (conj (z ^ 2)), Complex.mul_conj]
  rw [Complex.ofReal_re, Complex.normSq_eq_norm_sq, norm_pow, hz]
  norm_num

/-- Model of a simple zero on the line, with a Dottie center 32 units
to its right and radius 31. Every constant phase fails on this circle. -/
theorem fixed_conjugate_fails_for_line_zero_model :
    (∀ z : ℂ, ‖z‖ ≤ 1 → ((32 : ℂ) + 31 * z)^2 ≠ 0) ∧
    ¬ ∃ c : ℂ, ∀ z : ℂ, ‖z‖ = 1 →
      0 < (conj c * ((32 : ℂ) + 31 * z)^2).re := by
  constructor
  · intro z hz hZero
    have h := congrArg Complex.re ((pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp hZero)
    have hRe := (Complex.abs_re_le_norm z).trans hz
    norm_num [Complex.add_re, Complex.mul_re] at h
    linarith [(abs_le.mp hRe).1]
  · rintro ⟨c, hc⟩
    let zPlus : ℂ := ⟨-3/5, 4/5⟩
    let zMinus : ℂ := ⟨-3/5, -4/5⟩
    have hPlus : ‖zPlus‖ = 1 := by
      have h : ‖zPlus‖^2 = 1 := by
        rw [← Complex.normSq_eq_norm_sq]
        norm_num [zPlus, Complex.normSq_apply]
      nlinarith [norm_nonneg zPlus]
    have hMinus : ‖zMinus‖ = 1 := by
      have h : ‖zMinus‖^2 = 1 := by
        rw [← Complex.normSq_eq_norm_sq]
        norm_num [zMinus, Complex.normSq_apply]
      nlinarith [norm_nonneg zMinus]
    have h₁ := hc 1 (by simp)
    have h₂ := hc zPlus hPlus
    have h₃ := hc zMinus hMinus
    norm_num [zPlus, zMinus, pow_two, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im] at h₁ h₂ h₃
    linarith

def sexticVolumeExponent (δ U : ℝ) : ℝ :=
  Real.log (max 1 (sexticSmallerDiskVolume δ U)) / U

theorem sexticVolumeExponent_le_iff {δ U κ : ℝ} (hU : 0 < U) (hκ : 0 ≤ κ) :
    sexticVolumeExponent δ U ≤ κ ↔ sexticSmallerDiskVolume δ U ≤ Real.exp (κ * U) := by
  unfold sexticVolumeExponent
  rw [div_le_iff₀ hU, Real.log_le_iff_le_exp (zero_lt_one.trans_le (le_max_left _ _)), max_le_iff]
  exact ⟨And.right, fun h => ⟨Real.one_le_exp_iff.mpr (mul_nonneg hκ hU.le), h⟩⟩

theorem sextic_offline_zero_forces_late_volume_exponent {κ δ : ℝ}
    (hκ : 0 < κ) (hκ₁ : κ < 1) (hδ : 0 < δ)
    {w : ℂ} (hw : 1 / 2 + κ < w.re) (hz : discriminant23CharacterFold w = 0) :
    ∃ U₀ : ℝ, ∀ U ≥ U₀, κ < sexticVolumeExponent δ U := by
  obtain ⟨V, hV⟩ := discriminant23_offline_zero_forces_both_prime_areas hκ hκ₁ hδ hw hz
  refine ⟨max V 1, fun U hU => lt_of_not_ge fun h => ?_⟩
  have hUp : 0 < U := one_pos.trans_le ((le_max_right _ _).trans hU)
  have hle := (sexticVolumeExponent_le_iff hUp hκ.le).mp h
  rw [sextic_smaller_volume_eq_prime_area] at hle
  exact (not_lt_of_ge hle) (hV U ((le_max_left _ _).trans hU))

theorem sextic_zero_forces_pair_failure_and_late_volume {κ δ : ℝ}
    (hκ : 0 < κ) (hδ : 0 < δ) {w : ℂ}
    (hw : 1 / 2 + κ < w.re) (hu : w.re < 1) (hz : discriminant23CharacterFold w = 0) :
    ∃ n : ℕ, let T := w.im + 1 / 512
      let center := dottieScaledRightCenter T n
      let radius := dottieScaledRadius n
      w ∈ closedBall center radius ∧
      (∀ (c : ℂ) (b : ℝ), 0 < b → ∃ z ∈ sphere center radius,
        pairedPaintFloor (conj c * sexticClassSquare z).re
          (conj c * sexticClassSquare (2 * center - z)).re < b) ∧
      ∃ U₀ : ℝ, ∀ U ≥ U₀, κ < sexticVolumeExponent δ U := by
  have hEdge : w.re ≤ 7 / 8 :=
    le_of_not_gt (fun he => discriminant23_character_ne_zero_above_seven_eighths he hu hz)
  obtain ⟨n, hn⟩ := exists_dottieDepthGap_lt (show 0 < w.re - 1 / 2 by linarith)
  obtain ⟨j, _, hj⟩ := dottie_levels_through_cover n hn.le (by linarith)
  refine ⟨j, hj, ?_, sextic_offline_zero_forces_late_volume_exponent hκ (by linarith) hδ hw hz⟩
  intro c b hb
  by_contra! hPair
  exact sextic_boundary_excludes_disk (sextic_boundary_of_paired_paint c hb hPair) hj hz

end
end PrimeHorn

#print axioms PrimeHorn.pairedPaintFloor_eq_min
#print axioms PrimeHorn.sextic_boundary_of_factored_paired_paint
#print axioms PrimeHorn.sextic_boundary_of_paired_paint
#print axioms PrimeHorn.sextic_full_circle_error_of_derivative
#print axioms PrimeHorn.sextic_boundary_iff_nonzero_on_closed_disk
#print axioms PrimeHorn.exists_dottieDepthGap_lt
#print axioms PrimeHorn.sextic_all_dottie_boundaries_iff_class_zeros_on_line
#print axioms PrimeHorn.moving_conjugate_square_example
#print axioms PrimeHorn.fixed_conjugate_fails_for_line_zero_model
#print axioms PrimeHorn.sexticVolumeExponent_le_iff
#print axioms PrimeHorn.sextic_offline_zero_forces_late_volume_exponent
#print axioms PrimeHorn.sextic_zero_forces_pair_failure_and_late_volume
