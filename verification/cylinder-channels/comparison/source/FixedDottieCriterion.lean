import FixedDottieGrid
import DottieGlobalTailLinked
import DedekindWeightedDottieCompleteness

/-!
# A cofinal sequence of prescribed disk tests for Dedekind zeta

The lists of centers and radii use only N and H. The witnesses depend on K.
In particular a failure in any one box persists on all larger boxes.
-/

namespace FieldTarget.FixedDottieMesh

open SuperZeta.StirlingCorrection Metric ArtinPrimitiveRootsConjecture
open DedekindZetaZeroFree.AbelianQuotient

noncomputable section

def point (a : Address) : ℂ := dottieScaledRightCenter (height a.1 a.2) (5*a.1)

def size (a : Address) : ℝ := dottieScaledRadius (5*a.1)

/-- A cofinal set of successful boxes. Depth and height must grow together. -/
def CofinalBoxes (Pass : ℕ → ℕ → Prop) : Prop :=
  ∀ n : ℕ, ∃ N ≥ n, ∃ H ≥ n, Pass N H

variable (K : Type) [Field K] [NumberField K]

def Clear (N H : ℕ) : Prop := ∀ a ∈ grid N H, ∀ z ∈ closedBall (point a) (size a),
    mixedThetaContinuation K z ≠ 0

def Weighted (N H : ℕ) : Prop := ∀ a ∈ grid N H, ∃ (m : ℕ) (b : Fin m → ℚ × ℚ),
    IsDottieCompletedWeightedSampleCertificate K (height a.1 a.2) (5*a.1)
      (dottieRationalWeight (point a) b)

theorem weighted_iff_clear (N H : ℕ) : Weighted K N H ↔ Clear K N H := by
  constructor
  · intro h a ha z hz
    obtain ⟨_, _, hcert⟩ := h a ha
    exact mixedTheta_ne_zero_of_dottie_weighted_samples K ⟨_, hcert⟩ hz
  · intro h a ha
    exact exists_dottieRationalWeightedSamples_of_nonzero K _ _ (h a ha)

theorem zero_free_rectangle {N H : ℕ} (h : Clear K N H) {w : ℂ}
    (hlo : 1/2 + clearance N ≤ w.re) (hhi : w.re ≤ 1/2 + 16/33)
    (him : 0 ≤ w.im) (hH : w.im ≤ H) : mixedThetaContinuation K w ≠ 0 := by
  obtain ⟨a, ha, hw⟩ := covers hlo hhi him hH
  exact h a ha w (ball_subset_closedBall (inside hw))

theorem rh_of_cofinal_clear (h : CofinalBoxes (Clear K)) : DedekindZetaRH K := by
  apply (EighthPass.dedekindZetaRH_iff_seven_eighths_nonnegative_band K).mpr
  intro w hlo hhi him
  obtain ⟨n, hn⟩ := eventually_clear (sub_pos.mpr hlo)
  obtain ⟨m, hm⟩ := exists_nat_gt w.im
  obtain ⟨N, hN, H, hH, hg⟩ := h (max n m)
  have h₁ := hn N ((le_max_left _ _).trans hN)
  have h₂ : m ≤ H := (le_max_right _ _).trans hH
  exact zero_free_rectangle K hg (by linarith only [h₁]) (by linarith only [hhi])
    him (hm.le.trans (by exact_mod_cast h₂))

theorem clear_of_rh (h : DedekindZetaRH K) (N H : ℕ) : Clear K N H := by
  intro a _ z hz hz0
  have hs := dottieScaledRightDisk_strip (T := height a.1 a.2) (n := 5*a.1) hz
  exact (ne_of_gt hs.1) (h (mixedThetaContinuation K) (mixedThetaContinuation_isDedekind K)
    z (by linarith only [hs.1]) hs.2 hz0)

/-- The generic interface used by stronger finite witnesses. -/
theorem cofinal_criterion {Pass : ℕ → ℕ → Prop}
    (sound : ∀ N H, Pass N H → Clear K N H)
    (complete : DedekindZetaRH K → ∀ N H, Pass N H) :
    DedekindZetaRH K ↔ CofinalBoxes Pass := by
  refine ⟨fun h n => ⟨n, le_rfl, n, le_rfl, complete h n n⟩, fun h => rh_of_cofinal_clear K ?_⟩
  intro n
  obtain ⟨N,hN,H,hH,hp⟩ := h n
  exact ⟨N,hN,H,hH,sound N H hp⟩

theorem rh_iff_cofinal_weighted : DedekindZetaRH K ↔ CofinalBoxes (Weighted K) :=
  cofinal_criterion K (fun N H => (weighted_iff_clear K N H).mp)
    (fun h N H => (weighted_iff_clear K N H).mpr (clear_of_rh K h N H))

theorem cofinal_weighted_iff_original :
    CofinalBoxes (Weighted K) ↔ HasDottieCompletedWeightedSamplesToSevenEighths K :=
  (rh_iff_cofinal_weighted K).symm.trans
    (EighthPass.dedekindZetaRH_iff_completed_weighted_samples_to_seven_eighths K)

end
end FieldTarget.FixedDottieMesh

#print axioms FieldTarget.FixedDottieMesh.weighted_iff_clear
#print axioms FieldTarget.FixedDottieMesh.zero_free_rectangle
#print axioms FieldTarget.FixedDottieMesh.rh_of_cofinal_clear
#print axioms FieldTarget.FixedDottieMesh.clear_of_rh
#print axioms FieldTarget.FixedDottieMesh.cofinal_criterion
#print axioms FieldTarget.FixedDottieMesh.rh_iff_cofinal_weighted
#print axioms FieldTarget.FixedDottieMesh.cofinal_weighted_iff_original
