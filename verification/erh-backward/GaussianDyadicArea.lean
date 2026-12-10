import GaussianBackwardWindows
import CylinderDyadicWindows

/-! The original discrete-window transport, applied to the positive integral
of the actual Gaussian. The area being restricted to subintervals is the
same integral on both sides of the equivalence. -/
namespace FieldTarget
open MeasureTheory Set DyadicPrimeWindow ERH.ExternalResearch CylinderWindows
noncomputable section

variable (K : Type*) [Field K] [NumberField K]

def gaussianIntervalArea (a b : ℝ) : ℝ :=
  ∫ u in Icc a b, max (logGaussian (allFieldGaussianCoeff K) u) 0

theorem gaussianIntervalArea_eq_window (δ U : ℝ) :
    gaussianIntervalArea K U ((1+δ)*U) =
      windowPositiveArea (logGaussian (allFieldGaussianCoeff K)) 0 δ U := by
  simp [gaussianIntervalArea, windowPositiveArea]

theorem gaussianIntervalArea_subwindow {a c d b : ℝ} (hac : a ≤ c) (hdb : d ≤ b) :
    gaussianIntervalArea K c d ≤ gaussianIntervalArea K a b := by
  apply setIntegral_mono_set (logGaussian_positive_integrable (backward_window_summable K) a b)
  · exact Filter.Eventually.of_forall (fun _ ↦ le_max_right _ _)
  · exact Filter.Eventually.of_forall (Icc_subset_Icc hac hdb)

/-- The grid width is chosen before the lower bound on the window's start.
The optional nonnegative start in the historical budget follows by cofinality. -/
theorem gaussian_area_iff_historical_dyadic :
    AllFieldGaussianAreaBudget K ↔ DyadicBudget (gaussianIntervalArea K) := by
  constructor
  · intro h
    apply dyadicBudget_of_windowBudget (fun _ hac _ hdb ↦ gaussianIntervalArea_subwindow K hac hdb)
    intro κ hκ hκ'
    obtain ⟨δ, hδ, hwin⟩ := h κ hκ hκ'
    refine ⟨δ, hδ, fun t ↦ ?_⟩
    obtain ⟨U, hU, harea⟩ := hwin (max t 0)
    exact ⟨U, (le_max_left _ _).trans hU, (le_max_right _ _).trans hU,
      (gaussianIntervalArea_eq_window K δ U).le.trans harea⟩
  · intro h κ hκ hκ'
    obtain ⟨δ, hδ, hwin⟩ := windowBudget_of_dyadicBudget h κ hκ hκ'
    refine ⟨δ, hδ, fun t ↦ ?_⟩
    obtain ⟨U, hU, _, harea⟩ := hwin t
    exact ⟨U, hU, (gaussianIntervalArea_eq_window K δ U).ge.trans harea⟩

end

theorem supplied_erh_of_all_field_dyadic_gaussian_areas
    (h : ∀ (K : Type) [Field K] [NumberField K],
      CylinderWindows.DyadicBudget (gaussianIntervalArea K)) : ExtendedRiemannHypothesis.Statement :=
  supplied_erh_of_all_field_gaussian_areas (fun K _ _ ↦ (gaussian_area_iff_historical_dyadic K).mpr (h K))

end FieldTarget

#print axioms FieldTarget.CylinderWindows.windowBudget_of_dyadicBudget
#print axioms FieldTarget.CylinderWindows.dyadicBudget_of_windowBudget
#print axioms FieldTarget.gaussianIntervalArea_eq_window
#print axioms FieldTarget.gaussianIntervalArea_subwindow
#print axioms FieldTarget.gaussian_area_iff_historical_dyadic
#print axioms FieldTarget.supplied_erh_of_all_field_dyadic_gaussian_areas
