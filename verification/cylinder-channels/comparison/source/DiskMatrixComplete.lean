import DiskMatrixTest
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-!
# Completeness of the triangular matrix test

A zero-free closed inner disk suffices. The annulus between that disk and
the larger circle on which we bound F may contain zeros. We approximate
the reciprocal on a slightly enlarged inner disk, then control the tail of
WF−1 using the original outer radius.
-/

namespace FieldTarget.DiskMatrix

open Metric Finset Filter Set
open scoped Topology

noncomputable section

/-- There is room for two intermediate radii before encountering any zero. -/
theorem two_radii {F : ℂ → ℂ} {c : ℂ} {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R)
    (hF : DifferentiableOn ℂ F (closedBall c R))
    (h : ∀ z ∈ closedBall c r, F z ≠ 0) :
    ∃ s t : ℝ, r < s ∧ s < t ∧ t < R ∧ ∀ z ∈ closedBall c t, F z ≠ 0 := by
  let U := ball c R ∩ F ⁻¹' ({0}ᶜ : Set ℂ)
  have hU : IsOpen U :=
    (hF.mono ball_subset_closedBall).continuousOn.isOpen_inter_preimage
      isOpen_ball isOpen_compl_singleton
  have hsub : closedBall c r ⊆ U := by
    intro z hz
    exact ⟨closedBall_subset_ball hrR hz, h z hz⟩
  obtain ⟨η,hη,hopen⟩ := (isCompact_closedBall c r).exists_thickening_subset_open hU hsub
  rw [thickening_closedBall hη hr] at hopen
  let d := min η (R-r)
  have hd : 0 < d := lt_min hη (sub_pos.mpr hrR)
  have h₁ : d ≤ η := min_le_left _ _
  have h₂ : d ≤ R-r := min_le_right _ _
  refine ⟨r+d/4, r+d/2, by linarith only [hd], by linarith only [hd],
    by linarith only [hd,h₂], fun z hz => ?_⟩
  exact (hopen (closedBall_subset_ball (by linarith only [hd,h₁]) hz)).2

/-- One rational complex column makes every partial residual small. -/
theorem small_residual {F : ℂ → ℂ} {c : ℂ} {r R ε : ℝ}
    (hr : 0 ≤ r) (hrR : r < R)
    (hF : DifferentiableOn ℂ F (closedBall c R))
    (h : ∀ z ∈ closedBall c r, F z ≠ 0) (hε : 0 < ε) :
    ∃ (d : ℕ) (b : Fin d → ℚ × ℚ), ∀ m, residual (jet F c) b r m ≤ ε := by
  obtain ⟨s,t,hrs,hst,htR,ht⟩ := two_radii hr hrR hF h
  have hs := hr.trans_lt hrs
  have hf := hF.mono (closedBall_subset_closedBall (hst.trans htR).le)
  have hinv : DifferentiableOn ℂ (fun z => 1 / F z) (closedBall c t) :=
    (differentiableOn_const 1).div (hF.mono (closedBall_subset_closedBall htR.le)) ht
  obtain ⟨M,hM⟩ := (isCompact_closedBall c s).exists_bound_of_continuousOn hf.continuousOn
  let B := max 1 M
  let δ := ε * (1-r/s)
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  have hq : 0 < 1-r/s := sub_pos.mpr ((div_lt_one hs).mpr hrs)
  have hδ : 0 < δ := mul_pos hε hq
  obtain ⟨d,b,hb⟩ := exists_dottieRationalWeight_approx hs.le hst (div_pos hδ hB) hinv
  let W := dottieRationalWeight c b
  have hsmall (z : ℂ) (hz : z ∈ sphere c s) : ‖defect W F z‖ ≤ δ := by
    have hz' := sphere_subset_closedBall hz
    have hn := ht z (closedBall_subset_closedBall hst.le hz')
    have he : defect W F z = (W z - 1 / F z) * F z := by
      change W z * F z - 1 = _
      rw [sub_mul, div_mul_cancel₀ _ hn]
    rw [he, norm_mul]
    exact (mul_le_mul (hb z hz').le ((hM z hz').trans (le_max_right 1 M))
      (norm_nonneg _) (div_pos hδ hB).le).trans_eq (div_mul_cancel₀ _ hB.ne')
  refine ⟨d,b,fun m => ?_⟩
  rw [residual_eq_mass (hf.analyticAt (closedBall_mem_nhds c hs))]
  exact (mass_le (defect_diff hf b) hsmall hδ.le hr hrs m).trans_eq
    (mul_inv_cancel_right₀ hq.ne' ε)

/-- Fix the column first. All sufficiently long truncations then work. -/
theorem eventually_small {F : ℂ → ℂ} {c : ℂ} {r R ε : ℝ}
    (hr : 0 ≤ r) (hrR : r < R)
    (hF : DifferentiableOn ℂ F (closedBall c R))
    (h : ∀ z ∈ closedBall c r, F z ≠ 0) (B : ℝ) (hε : 0 < ε) :
    ∃ (d : ℕ) (b : Fin d → ℚ × ℚ), ∀ᶠ m : ℕ in atTop,
      d ≤ m ∧ score (jet F c) b r R B m < ε := by
  obtain ⟨d,b,hb⟩ := small_residual hr hrR hF h (half_pos hε)
  refine ⟨d,b,?_⟩
  filter_upwards [eventually_ge_atTop d,
    (tail_zero hr hrR (cap b R * B + 1)).eventually (gt_mem_nhds (half_pos hε))] with m hdm hm
  refine ⟨hdm, ?_⟩
  rw [score]
  exact (add_lt_add_of_le_of_lt (hb m) hm).trans_eq (add_halves ε)

/-- Equivalence on a single closed disk, even when the outer annulus contains zeros. -/
theorem nonzero_iff_matrix {F : ℂ → ℂ} {c : ℂ} {r R B : ℝ}
    (hr : 0 ≤ r) (hrR : r < R) (hF : DifferentiableOn ℂ F (closedBall c R))
    (hB : ∀ w ∈ sphere c R, ‖F w‖ ≤ B) :
    (∀ z ∈ closedBall c r, F z ≠ 0) ↔
      ∃ (d : ℕ) (b : Fin d → ℚ × ℚ) (m : ℕ), d ≤ m ∧ score (jet F c) b r R B m < 1 := by
  constructor
  · intro h
    obtain ⟨d,b,hb⟩ := eventually_small hr hrR hF h B zero_lt_one
    exact ⟨d,b,hb.exists⟩
  · rintro ⟨_,_,_,_,h⟩
    exact no_zero hF hB hrR h

end
end FieldTarget.DiskMatrix

#print axioms FieldTarget.DiskMatrix.two_radii
#print axioms FieldTarget.DiskMatrix.small_residual
#print axioms FieldTarget.DiskMatrix.eventually_small
#print axioms FieldTarget.DiskMatrix.nonzero_iff_matrix
