import DottieDyadicGeometry
import Discriminant23RealFold
import Gauss23StripReflection
import Discriminant23PaintedFrobenius
import DedekindWeightedDottieSamples
import Mathlib.Analysis.Analytic.IsolatedZeros

namespace PrimeHorn

open Complex FieldTarget Metric Set
open SuperZeta.StirlingCorrection
open scoped ComplexConjugate
open scoped Topology

noncomputable section

/-- The distance from the line to the nearest edge of the level-n disk. -/
def dottieDepthGap (n : ℕ) : ℝ := dottieRingScale n / 2048

theorem dottieDepthGap_pos (n : ℕ) : 0 < dottieDepthGap n :=
  div_pos (dottieRingScale_pos n) (by norm_num)

private theorem dottieDepthGap_zero : dottieDepthGap 0 = 1/128 := by
  norm_num [dottieDepthGap,dottieRingScale]

theorem dottieDepthGap_succ (n : ℕ) : dottieDepthGap (n+1) = dottieDepthGap n / 2 := by
  simp only [dottieDepthGap,dottieRingScale,pow_succ]
  ring

theorem dottieDepthGap_le (n : ℕ) : dottieDepthGap n ≤ 1/128 := by
  have h : (1/2 : ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  unfold dottieDepthGap dottieRingScale
  linarith

private theorem mem_dottieDisk_of_own_height_bounds {w : ℂ} {n : ℕ}
    (hl : dottieDepthGap n ≤ w.re-1/2) (hr : w.re-1/2 ≤ 63*dottieDepthGap n) :
    w ∈ closedBall (dottieScaledRightCenter (w.im+1/512) n) (dottieScaledRadius n) := by
  have h : w - dottieScaledRightCenter (w.im + 1/512) n =
      ((w.re - (1/2 + dottieRingScale n/64) : ℝ) : ℂ) := by
    apply Complex.ext
    · rfl
    · simp [dottieScaledRightCenter]
  rw [mem_closedBall, dist_eq_norm, h, Complex.norm_real, Real.norm_eq_abs, dottieScaledRadius]
  unfold dottieDepthGap at hl hr
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Keeping every level through n covers the right band down to that level's
inner edge, at the original height of each input. -/
theorem dottie_levels_through_cover (n : ℕ) {w : ℂ}
    (hl : dottieDepthGap n ≤ w.re-1/2) (hr : w.re ≤ 127/128) :
    ∃ j ≤ n, w ∈ closedBall (dottieScaledRightCenter (w.im+1/512) j) (dottieScaledRadius j) := by
  induction n with
  | zero =>
    exact ⟨0,le_rfl,mem_dottieDisk_of_own_height_bounds hl (by rw [dottieDepthGap_zero]; linarith)⟩
  | succ n ih =>
    by_cases h : dottieDepthGap n ≤ w.re-1/2
    · obtain ⟨j,hj,hw⟩ := ih h
      exact ⟨j,hj.trans (Nat.le_succ n),hw⟩
    · have hpos := dottieDepthGap_pos n
      exact ⟨n+1,le_rfl,mem_dottieDisk_of_own_height_bounds hl (by
        rw [dottieDepthGap_succ]
        linarith [lt_of_not_ge h])⟩

/-- Every point a positive distance from the line is missed by all
sufficiently deep disks, uniformly in their spectral height. -/
theorem dottie_deep_disks_miss_fixed_right_input {w : ℂ} (hw : 1/2 < w.re) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ T : ℝ,
      w ∉ closedBall (dottieScaledRightCenter T n) (dottieScaledRadius n) := by
  have hx : 0 < (128/63 : ℝ)*(w.re-1/2) := mul_pos (by norm_num) (sub_pos.mpr hw)
  obtain ⟨N,hN⟩ := exists_pow_lt_of_lt_one hx (by norm_num : (1/2 : ℝ)<1)
  refine ⟨N,fun n hn T hd => ?_⟩
  have hMono : (1/2 : ℝ)^n ≤ (1/2 : ℝ)^N :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
  have hhit := (dottieScaledRightDisk_real_bounds hd).2
  unfold dottieRingScale at hhit
  linarith

abbrev sexticClassSquare (w : ℂ) : ℂ := discriminant23CharacterFold w ^ 2

/-- Exact signed margin on the recovered class square. The painted
quotient supplies this reading on any chart containing the disk. -/
def HasSexticDottieBoundary (n : ℕ) (T : ℝ) : Prop :=
  ∃ W : ℂ → ℂ, DifferentiableOn ℂ W (closedBall (dottieScaledRightCenter T n) (dottieScaledRadius n)) ∧
    ∃ b > (0 : ℝ), ∀ z ∈ sphere (dottieScaledRightCenter T n) (dottieScaledRadius n),
      (W z * sexticClassSquare z).im ≤ -b

theorem sextic_boundary_excludes_disk {n : ℕ} {T : ℝ}
    (h : HasSexticDottieBoundary n T) {w : ℂ}
    (hw : w ∈ closedBall (dottieScaledRightCenter T n) (dottieScaledRadius n)) :
    discriminant23CharacterFold w ≠ 0 := by
  obtain ⟨W,hW,b,hb,hSign⟩ := h
  have hNon := dottie_disk_nonzero_of_local_signed_boundary
    (hW.mul (discriminant23CharacterFold_differentiable.pow 2).differentiableOn) hb hSign hw
  intro hz
  apply hNon
  simp [hz]

/-- Quaternion conjugation cancels the paint in the sum. The ordered
reading of the difference isolates the other axis despite its doubled paint. -/
theorem conjugate_paint_channels (a b : ℂ) :
    readPaint (packPaint a b + star (packPaint a b)) = (a + conj a, 0) ∧
    readPaint (packPaint a b - star (packPaint a b)) = (a - conj a, 2*b) := by
  have hs : packPaint a b + star (packPaint a b) = packPaint (a + conj a) 0 := by
    apply Quaternion.ext <;> simp [packPaint]
  have hd : packPaint a b - star (packPaint a b) = packPaint (a - conj a) (2*b) := by
    apply Quaternion.ext <;> simp [packPaint, Complex.mul_re, Complex.mul_im] <;> ring
  rw [hs,hd,readPaint_pack,readPaint_pack]
  exact ⟨rfl,rfl⟩

/-- Take the reflected boundary value and the opposite paint. The full
reflected quaternion is then the conjugate of the original quaternion. -/
theorem sextic_reflected_weighted_paint (W : ℂ → ℂ) (w ink : ℂ) :
    packPaint (conj (W w) * sexticClassSquare (1-conj w)) (-ink) =
      star (packPaint (W w * sexticClassSquare w) ink) := by
  have h : sexticClassSquare (1-conj w) = conj (sexticClassSquare w) := by
    simp only [sexticClassSquare, discriminant23_characterFold_same_height_reflection, map_pow]
  have hs (a b : ℂ) : packPaint (conj a) (-b) = star (packPaint a b) := by
    apply Quaternion.ext <;> simp [packPaint]
  rw [h, ← map_mul]
  exact hs _ _

/-- Freeze the conjugate of a reference reading and rotate it by -i.
A verified error smaller than the reference norm gives a strict margin. -/
theorem sextic_boundary_of_conjugate_reference {n : ℕ} {T error : ℝ}
    (c : ℂ) (he₀ : 0 ≤ error) (he : error < ‖c‖)
    (hError : ∀ z ∈ sphere (dottieScaledRightCenter T n) (dottieScaledRadius n),
      ‖sexticClassSquare z - c‖ ≤ error) :
    HasSexticDottieBoundary n T := by
  refine ⟨fun _ => -Complex.I * conj c,differentiableOn_const _,
    ‖c‖*(‖c‖-error),mul_pos (he₀.trans_lt he) (sub_pos.mpr he),fun z hz => ?_⟩
  have hNorm : ‖conj c * (sexticClassSquare z - c)‖ ≤ ‖c‖*error := by
    rw [norm_mul,Complex.norm_conj]
    exact mul_le_mul_of_nonneg_left (hError z hz) (norm_nonneg _)
  have hRe : -(‖c‖*error) ≤ (conj c * (sexticClassSquare z - c)).re :=
    (abs_le.mp ((Complex.abs_re_le_norm _).trans hNorm)).1
  have hSq : (conj c * c).re = ‖c‖^2 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp [Complex.mul_re,Complex.normSq_apply]
  rw [mul_sub,Complex.sub_re,hSq] at hRe
  change ((-Complex.I * conj c) * sexticClassSquare z).im ≤ _
  have hRotate (u : ℂ) : ((-Complex.I)*u).im = -u.re := by simp [Complex.mul_im]
  rw [mul_assoc,hRotate]
  nlinarith only [hRe]

/-- At each fixed height the actual class function has signed certificates
on all sufficiently deep disks. This is the pointwise-in-height quantifier
order furnished by isolated zeros. -/
theorem sextic_eventual_deep_boundaries_at_fixed_height (T : ℝ) :
    ∃ N : ℕ, ∀ n ≥ N, HasSexticDottieBoundary n T := by
  let c : ℂ := ⟨1/2, T-1/512⟩
  have ha : AnalyticOnNhd ℂ discriminant23CharacterFold (Set.univ : Set ℂ) :=
    fun z _ => discriminant23CharacterFold_differentiable.analyticAt z
  have hp : ∀ᶠ z in 𝓝[≠] c, discriminant23CharacterFold z ≠ 0 := by
    rcases (ha c (Set.mem_univ c)).eventually_eq_zero_or_eventually_ne_zero with hz | hz
    · have hAll := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
        (Set.mem_univ c) hz
      have hOne : discriminant23CharacterFold 1 = 0 := hAll (Set.mem_univ (1 : ℂ))
      have hPos := discriminant23_characterFold_re_pos_ofReal 1
      simp only [ofReal_one,hOne,zero_re,lt_irrefl] at hPos
    · exact hz
  obtain ⟨s,hs,hSub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hp
  obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp hs
  obtain ⟨N,hN⟩ := exists_pow_lt_of_lt_one (show 0 < (128/63 : ℝ)*ε by positivity)
    (by norm_num : (1/2 : ℝ)<1)
  refine ⟨N,fun n hn => ?_⟩
  let D := closedBall (dottieScaledRightCenter T n) (dottieScaledRadius n)
  have hnz (z : ℂ) (hz : z ∈ D) : sexticClassSquare z ≠ 0 := by
    have hneq : z ≠ c := by
      intro he
      have hright := (dottieScaledRightDisk_strip hz).1
      rw [he] at hright
      exact lt_irrefl _ hright
    have hdist : dist (dottieScaledRightCenter T n) c = dottieRingScale n/64 := by
      rw [dist_eq_norm, show dottieScaledRightCenter T n - c =
          ((dottieRingScale n/64 : ℝ) : ℂ) by
            apply Complex.ext <;> simp [c,dottieScaledRightCenter]]
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (div_pos (dottieRingScale_pos n) (by norm_num))]
    have hSmall : dist z c < ε := by
      have hTri := dist_triangle z (dottieScaledRightCenter T n) c
      have hRad := mem_closedBall.mp hz
      have hMono : (1/2 : ℝ)^n ≤ (1/2 : ℝ)^N :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
      rw [hdist] at hTri
      simp only [dottieScaledRadius, dottieRingScale] at hRad hTri
      linarith
    have hValue : discriminant23CharacterFold z ≠ 0 :=
      hSub ⟨hBall (mem_ball.mpr hSmall), by simpa only [mem_compl_iff,mem_singleton_iff] using hneq⟩
    exact pow_ne_zero _ hValue
  refine ⟨fun z => -Complex.I / sexticClassSquare z, ?_,1,one_pos,?_⟩
  · exact (differentiableOn_const _).div
      (discriminant23CharacterFold_differentiable.pow 2).differentiableOn hnz
  · intro z hz
    have he := hnz z (sphere_subset_closedBall hz)
    rw [div_mul_cancel₀ _ he]
    simp

end
end PrimeHorn

#print axioms PrimeHorn.dottieDepthGap_pos
#print axioms PrimeHorn.dottieDepthGap_succ
#print axioms PrimeHorn.dottieDepthGap_le
#print axioms PrimeHorn.dottie_levels_through_cover
#print axioms PrimeHorn.dottie_deep_disks_miss_fixed_right_input
#print axioms PrimeHorn.sexticClassSquare
#print axioms PrimeHorn.HasSexticDottieBoundary
#print axioms PrimeHorn.sextic_boundary_excludes_disk
#print axioms PrimeHorn.conjugate_paint_channels
#print axioms PrimeHorn.sextic_reflected_weighted_paint
#print axioms PrimeHorn.sextic_boundary_of_conjugate_reference
#print axioms PrimeHorn.sextic_eventual_deep_boundaries_at_fixed_height
