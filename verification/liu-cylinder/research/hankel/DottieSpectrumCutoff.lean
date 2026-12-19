import SuperZeta.UnitSpectrum
import DottieMarkedHeight
import DedekindRationalCalibration
import RecoveryJet

/-! The real Dottie root fixes the first term of the unit spectrum.
In the lower strip use the continued sum, with its entire correction.
The statement here is for the rational field. -/

noncomputable section
namespace FieldTarget.CylinderThesis.DottieSpectrum

open Filter Set ArtinPrimitiveRootsConjecture SuperZeta UnitSpectrum
open SuperZeta.StirlingCorrection
open MeasureTheory NumberField
open FieldTarget.NewtonReview.SquareTest.PrimeExpansion

/-- The real member of the indexed family comes from the same fixed pair
at which the centerline has multiplier one and a strict fold. -/
theorem same_root :
    squaredRoot (.inl ()) = ((dottie^2 : ℝ) : ℂ) ∧
    Reciprocal.step (Dottie.parameter dottie) (Dottie.phasePair dottie) = Dottie.phasePair dottie ∧
    deriv (Reciprocal.scalarReturn (Dottie.parameter dottie)) (Dottie.phasePair dottie).1 = 1 ∧
    deriv (deriv Dottie.height) dottie < 0 := by
  have h := Dottie.dottie_fixed_multiplier dottie_spec.1 dottie_spec.2
  exact ⟨rfl,h.1,h.2.1,Dottie.dottie_curvature_neg dottie_spec.1 dottie_spec.2⟩

/-- Identify the representative on the convergence half-plane, then use
uniqueness of continuation to range over all rational field representatives. -/
theorem rational_zeta : IsDedekindZeta ℚ riemannZeta := by
  constructor
  · exact fun w hw => (differentiableAt_riemannZeta hw).differentiableWithinAt
  · intro w hw
    have h : (fun n ↦ (Nat.card {J : Ideal (𝓞 ℚ) // J.absNorm = n} : ℂ)) = 1 := by
      funext n
      simp [rat_ideal_norm_card]
    rw [NumberField.dedekindZeta, h]
    exact (LSeries_one_eq_riemannZeta hw).symm

def Meeting (s : ℂ) : Prop := continuation s = Reference.entireCorrection 1 s

def Quarter : Prop := ∀ s : ℂ, 0 < s.re → s.re < 1/2 → Meeting s → s.re = 1/4

theorem quarter_iff_field : Quarter ↔ DedekindZetaRH ℚ := by
  rw [dedekindZetaRH_iff_strip rational_zeta]
  constructor
  · intro h w h0 h1 hz
    have he : (w/2).re = w.re/2 := by simp
    have hs : 0 < (w/2).re := by linarith
    have hu : (w/2).re < 1/2 := by linarith
    have meet : Meeting (w/2) := (equality_iff_riemann_zero hs hu).2.mpr
      (by rw [show 2*(w/2) = w by ring, hz])
    linarith only [he, h _ hs hu meet]
  · intro h s h0 h1 hz
    have he : (2*s).re = 2*s.re := by simp
    have hq := h (2*s) (by linarith) (by linarith)
      ((equality_iff_riemann_zero h0 h1).2.mp hz)
    linarith only [he,hq]

theorem quarter_iff_pass : Quarter ↔ ∃ᶠ n : ℕ in atTop, Pass ℚ n :=
  quarter_iff_field.trans (field_iff_pass ℚ)

theorem quarter_iff_recovery : Quarter ↔ Region ℚ :=
  quarter_iff_field.trans (field_iff_region ℚ)

/-- This implication locates a putative meeting in the marked Dottie band
and gives the fixed polynomial obstruction with an arbitrary margin.
It does not assert that this band contains a meeting. -/
theorem marked_failure {w : ℂ}
    (hre : w.re ∈ Icc (1/2 + 1/2048) (1/2 + 63/2048))
    (him : w.im + 1/512 ∈ Icc (dottieHeight - 10^8) (dottieHeight + 10^8))
    (meet : Meeting (w/2)) {M : ℝ} (hm : 0 ≤ M) :
    (∃! x : ℝ, 0 < x ∧
      x ∈ Icc (archivedDottieFlank - dottieFlankWidth) (archivedDottieFlank + dottieFlankWidth) ∧
      dottieHeightAtFlank x = w.im + 1/512 ∧
      w ∈ Metric.closedBall (QuarticModel.archivedRightCenter (dottieHeightAtFlank x)) (31/2048)) ∧
    ∃ N : ℕ, ∃ z : ℕ → ℤ, (∀ i ≥ N, z i = 0) ∧ ∀ᶠ n : ℕ in atTop,
      ∃ q : Row n, coefficients q = z ∧ ∀ m : ℕ → Bool,
        M + diagonal ℚ m q < |(painted ℚ m q).snd| := by
  refine ⟨dottie_height_covers_witness_band hre him, fixed_paint_failure ℚ ?_ hm⟩
  intro h
  have he : (w/2).re = w.re/2 := by simp
  have hq := quarter_iff_field.mpr h (w/2) (by linarith [hre.1]) (by linarith [hre.2]) meet
  linarith [hre.1]

end FieldTarget.CylinderThesis.DottieSpectrum
end
#print axioms FieldTarget.CylinderThesis.DottieSpectrum.same_root
#print axioms FieldTarget.CylinderThesis.DottieSpectrum.quarter_iff_pass
#print axioms FieldTarget.CylinderThesis.DottieSpectrum.marked_failure
