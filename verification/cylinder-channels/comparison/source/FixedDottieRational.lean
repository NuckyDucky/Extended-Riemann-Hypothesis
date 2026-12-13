import FixedDottieRadii
import FixedDottieMoments
import DiskMatrixPass
import DiskMatrixComplete

/-!
# Rational matrix checks for prescribed Dottie disks

The radii are exact rationals. The enclosing data account for two sources of
error, the omitted Mellin tail and the approximation of a finite moment.
Only the final matrix comparison uses exclusively rational arithmetic.
-/

namespace FieldTarget.FixedDottieMesh

open DiskMatrix Metric Filter
open DedekindZetaZeroFree.AbelianQuotient
open scoped Topology

theorem pointQ_cast (a : Address) : value (pointQ a) = point a := by
  have hre (x : ℚ × ℚ) : (value x).re = (x.1 : ℝ) := by simp [value]
  have him (x : ℚ × ℚ) : (value x).im = (x.2 : ℝ) := by simp [value]
  apply Complex.ext
  · rw [hre, point, center_re, tick_eq]
    simp only [pointQ]
    push_cast
    ring
  · rw [him, point, center_im, tick_eq]
    simp only [pointQ]
    push_cast
    ring

theorem innerQ_cast (a : Address) : (innerQ a : ℝ) = size a := by
  rw [innerQ, size, radius_eq, tick_eq]
  push_cast
  ring

theorem outerQ_cast (a : Address) : (outerQ a : ℝ) = outer a := by
  rw [outerQ, outer, tick_eq]
  push_cast
  ring

theorem innerQ_nonneg (a : Address) : 0 ≤ innerQ a := by
  have h := (size_pos a).le
  rw [← innerQ_cast] at h
  exact_mod_cast h

theorem innerQ_lt_outerQ (a : Address) : innerQ a < outerQ a := by
  have h := size_lt_outer a
  rw [← innerQ_cast, ← outerQ_cast] at h
  exact_mod_cast h

noncomputable section

variable (K : Type) [Field K] [NumberField K]

/-- The enclosure is an analytic obligation on finitely many moments. The Boolean
check includes the rational signs, separation of radii and strict threshold. -/
def Covered (a : Address) (B : ℚ) (m S : ℕ) : Prop :=
  ∃ d ≤ m, ∃ b : Fin d → ℚ × ℚ, ∃ A : Fin m → ℚ × ℚ, ∃ e : Fin m → ℚ,
    (∀ i < m, thetaTail K S * (outer a)⁻¹ ^ i + ‖momentJet K S a i - column A i‖ ≤
      allow e i) ∧ passes A b e (innerQ a) (outerQ a) B = true

theorem reading_nonzero_iff (a : Address) :
    (∀ z ∈ closedBall (point a) (size a), mixedThetaCompletedReading K z ≠ 0) ↔
    (∀ z ∈ closedBall (point a) (size a), mixedThetaContinuation K z ≠ 0) := by
  refine forall_congr' fun z => forall_congr' fun hz => ?_
  obtain ⟨hl, hu⟩ := outer_strip a (closedBall_subset_closedBall (size_lt_outer a).le hz)
  exact not_congr (mixedThetaCompletedReading_zero_iff K z
    (by linarith only [hl]) (by linarith only [hu]))

/-- A passing witness controls the completed analytic reading on the entire
closed inner disk, so it also controls the continuation there. -/
theorem covered_sound (a : Address) (B : ℚ) (hB : fieldCap K ≤ B) {m S : ℕ}
    (hS : 1 ≤ S) (h : Covered K a B m S) :
    ∀ z ∈ closedBall (point a) (size a), mixedThetaContinuation K z ≠ 0 := by
  obtain ⟨d, _, b, A, e, hencl, hp⟩ := h
  have he : ∀ i < m, ‖jet (mixedThetaCompletedReading K) (point a) i - column A i‖ ≤
      allow e i := by
    intro i hi
    have ht := dist_triangle (jet (mixedThetaCompletedReading K) (point a) i)
      (momentJet K S a i) (column A i)
    simp only [dist_eq_norm] at ht
    have hm := moment_jet_error K (S := (S : ℝ)) (by exact_mod_cast hS) a i
    exact (ht.trans (add_le_add hm le_rfl)).trans (hencl i hi)
  have hs := score_lt_one_of_passes he hB hp
  rw [innerQ_cast, outerQ_cast] at hs
  exact (reading_nonzero_iff K a).mp (no_zero (outer_diff K a)
    (fun z hz => outer_bound K a z (sphere_subset_closedBall hz)) (size_lt_outer a) hs)

/-- Fix one inverse column for the whole quadrant of sufficiently large row
counts m and integration cutoffs S. Its length does not depend on either. -/
theorem eventually_ready (a : Address) (B : ℚ)
    (h : ∀ z ∈ closedBall (point a) (size a), mixedThetaContinuation K z ≠ 0) :
    ∃ (d : ℕ) (b : Fin d → ℚ × ℚ), ∀ᶠ p : ℕ × ℕ in atTop,
      d ≤ p.1 ∧ 1 ≤ p.2 ∧
      score (jet (mixedThetaCompletedReading K) (point a)) b (innerQ a) (outerQ a) B p.1 < 1/4 ∧
      noise b (fun i => thetaTail K p.2 * (outer a)⁻¹ ^ i) (innerQ a) p.1 < 1/32 := by
  obtain ⟨d, b, hb⟩ := DiskMatrix.eventually_small (size_pos a).le (size_lt_outer a)
    (outer_diff K a) ((reading_nonzero_iff K a).mpr h) B (show (0 : ℝ) < 1/4 by norm_num)
  have hlim : Tendsto (fun S : ℕ => cap b (size a) * (63 * thetaTail K S)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      ((thetaTail_nat_tendsto K).const_mul 63).const_mul (cap b (size a))
  obtain ⟨m₀, hm⟩ := eventually_atTop.mp hb
  obtain ⟨S₀, hS⟩ := eventually_atTop.mp ((eventually_ge_atTop (1 : ℕ)).and
    (hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1/32 by norm_num))))
  refine ⟨d, b, eventually_atTop.mpr ⟨(m₀, S₀), fun p hp => ?_⟩⟩
  rw [innerQ_cast, outerQ_cast]
  obtain ⟨hd, hs⟩ := hm p.1 hp.1
  obtain ⟨h₁, hn⟩ := hS p.2 hp.2
  exact ⟨hd, h₁, hs, (truncation_noise_le K p.2 a b p.1).trans_lt hn⟩

/-- Zero-freeness of just the inner disk gives passing witnesses for every
sufficiently large m and S. No relation between the rates of growth is needed. -/
theorem eventually_covered (a : Address) (B : ℚ) (hB0 : 0 ≤ B)
    (h : ∀ z ∈ closedBall (point a) (size a), mixedThetaContinuation K z ≠ 0) :
    ∀ᶠ p : ℕ × ℕ in atTop, Covered K a B p.1 p.2 := by
  obtain ⟨d, b, hready⟩ := eventually_ready K a B h
  filter_upwards [hready] with p hp
  obtain ⟨hd, hS, hs, hn⟩ := hp
  have hg := moment_jet_error K (S := (p.2 : ℝ)) (by exact_mod_cast hS) a
  obtain ⟨A, e, hv, _, hpass⟩ := exists_passes_near (innerQ_nonneg a) (innerQ_lt_outerQ a)
    hB0 hs (fun i _ => hg i) hn
  exact ⟨d, hd, b, A, e, hv, hpass⟩

end
end FieldTarget.FixedDottieMesh

#print axioms FieldTarget.FixedDottieMesh.pointQ_cast
#print axioms FieldTarget.FixedDottieMesh.innerQ_cast
#print axioms FieldTarget.FixedDottieMesh.outerQ_cast
#print axioms FieldTarget.FixedDottieMesh.innerQ_nonneg
#print axioms FieldTarget.FixedDottieMesh.innerQ_lt_outerQ
#print axioms FieldTarget.FixedDottieMesh.reading_nonzero_iff
#print axioms FieldTarget.FixedDottieMesh.covered_sound
#print axioms FieldTarget.FixedDottieMesh.eventually_ready
#print axioms FieldTarget.FixedDottieMesh.eventually_covered
