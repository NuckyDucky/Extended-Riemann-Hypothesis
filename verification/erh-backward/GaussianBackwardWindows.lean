import GaussianSignedFiniteTail
import GaussianSuppliedERH

/-! Backward from the exact supplied ERH receiver. No prefix-growth imports.
The new hypotheses are cofinal finite-window bounds, not assertions that they
already hold. The independent replay and axiom audit are mandatory. -/
namespace FieldTarget
open Complex ArtinPrimitiveRootsConjecture ERH.ExternalResearch DyadicPrimeWindow
open MeasureTheory Set
open scoped BigOperators
noncomputable section

variable (K : Type*) [Field K] [NumberField K]

theorem backward_window_summable :
    LSeriesSummable (fun n => (allFieldGaussianCoeff K n : ℂ)) 2 := by
  obtain ⟨Z,hZ,_⟩ := exists_dedekind_continuation_with_reflection K
  obtain ⟨R,_,hR⟩ := exists_entire_dedekind_regularization hZ
  obtain ⟨A,_,hA⟩ := GaussianCenteredHistoric.exists_entire_riemannZeta_sub_pole
  exact (allFieldGaussian_hasSum K hZ hR hA (by norm_num : 1 < (2:ℂ).re)).LSeriesSummable

theorem backward_area_le_of_continuous_upper (F : ℝ → ℝ) (hF : Continuous F)
    (δ U : ℝ)
    (h : ∀ u ∈ Icc U ((1+δ)*U), logGaussian (allFieldGaussianCoeff K) u ≤ F u) :
    windowPositiveArea (logGaussian (allFieldGaussianCoeff K)) 0 δ U ≤
      windowPositiveArea F 0 δ U := by
  have hI := logGaussian_positive_integrable (backward_window_summable K) U ((1+δ)*U)
  have hJ : IntegrableOn (fun u => max (F u) 0) (Icc U ((1+δ)*U)) :=
    (hF.max continuous_const).integrableOn_Icc
  have hle := setIntegral_mono_on hI hJ measurableSet_Icc
    (fun u hu => max_le_max (h u hu) (le_refl (0:ℝ)))
  simpa [windowPositiveArea] using hle

def backwardFiniteUpper (U V : ℝ) (N : ℕ) (u : ℝ) : ℝ :=
  Real.exp (-u/2)*finiteGaussian (allFieldGaussianCoeff K) (Real.exp (-u)) N +
    Real.exp (-U/2)*signedGaussianTailBudget N (Real.exp (-V))

theorem backwardFiniteUpper_continuous (U V : ℝ) (N : ℕ) :
    Continuous (backwardFiniteUpper K U V N) := by
  unfold backwardFiniteUpper finiteGaussian
  fun_prop

theorem backward_finite_area_upper (δ U : ℝ) (N : ℕ) :
    windowPositiveArea (logGaussian (allFieldGaussianCoeff K)) 0 δ U ≤
      windowPositiveArea (backwardFiniteUpper K U ((1+δ)*U) N) 0 δ U := by
  apply backward_area_le_of_continuous_upper K _
    (backwardFiniteUpper_continuous K U ((1+δ)*U) N) δ U
  intro u hu
  exact allFieldGaussian_signed_window K hu.1 hu.2 N

def BackwardFiniteWindowBudget : Prop :=
  ∀ κ : ℝ, 0 < κ → κ < 1/2 → ∃ δ > 0, ∀ U₀ : ℝ, ∃ U ≥ U₀,
    ∃ N : ℕ, windowPositiveArea (backwardFiniteUpper K U ((1+δ)*U) N) 0 δ U ≤
      Real.exp (κ*U)

theorem allFieldGaussian_area_of_backward_finite (h : BackwardFiniteWindowBudget K) :
    AllFieldGaussianAreaBudget K := by
  intro κ hκ hκ'
  obtain ⟨δ,hδ,hW⟩ := h κ hκ hκ'
  refine ⟨δ,hδ,fun U₀ => ?_⟩
  obtain ⟨U,hU,N,hA⟩ := hW U₀
  exact ⟨U,hU,(backward_finite_area_upper K δ U N).trans hA⟩

def backwardPrefixUpper (U V : ℝ) (N : ℕ) (A : ℕ → ℝ) (u : ℝ) : ℝ :=
  Real.exp (-u/2)*(A N*gaussianIndexWeight (Real.exp (-u)) N+
    ∑ n ∈ Finset.range N, A n*(gaussianIndexWeight (Real.exp (-u)) n-
      gaussianIndexWeight (Real.exp (-u)) (n+1)))+
    Real.exp (-U/2)*signedGaussianTailBudget N (Real.exp (-V))

theorem backwardPrefixUpper_continuous (U V : ℝ) (N : ℕ) (A : ℕ → ℝ) :
    Continuous (backwardPrefixUpper U V N A) := by
  unfold backwardPrefixUpper gaussianIndexWeight
  fun_prop

theorem backward_prefix_area_upper (δ U : ℝ) (N : ℕ) (A : ℕ → ℝ)
    (hA : ∀ n ≤ N, signedPrefix (allFieldGaussianCoeff K) n ≤ A n) :
    windowPositiveArea (logGaussian (allFieldGaussianCoeff K)) 0 δ U ≤
      windowPositiveArea (backwardPrefixUpper U ((1+δ)*U) N A) 0 δ U := by
  apply backward_area_le_of_continuous_upper K _
    (backwardPrefixUpper_continuous U ((1+δ)*U) N A) δ U
  intro u hu
  exact allFieldGaussian_signed_window_of_prefix K hu.1 hu.2 N A hA

def BackwardPrefixWindowBudget : Prop :=
  ∀ κ : ℝ, 0 < κ → κ < 1/2 → ∃ δ > 0, ∀ U₀ : ℝ, ∃ U ≥ U₀,
    ∃ (N : ℕ) (A : ℕ → ℝ),
      (∀ n ≤ N, signedPrefix (allFieldGaussianCoeff K) n ≤ A n) ∧
      windowPositiveArea (backwardPrefixUpper U ((1+δ)*U) N A) 0 δ U ≤
        Real.exp (κ*U)

theorem allFieldGaussian_area_of_backward_prefix (h : BackwardPrefixWindowBudget K) :
    AllFieldGaussianAreaBudget K := by
  intro κ hκ hκ'
  obtain ⟨δ,hδ,hW⟩ := h κ hκ hκ'
  refine ⟨δ,hδ,fun U₀ => ?_⟩
  obtain ⟨U,hU,N,A,hA,hBudget⟩ := hW U₀
  exact ⟨U,hU,(backward_prefix_area_upper K δ U N A hA).trans hBudget⟩

/-- Exact centered arithmetic before applying any bound. -/
theorem backward_centered_prefix (N : ℕ) :
    signedPrefix (allFieldGaussianCoeff K) N =
      (N:ℝ) - ∑ p ∈ (Finset.range (N+1)).filter Nat.Prime, numberFieldMangoldt K p := by
  classical
  have hcount : (∑ n ∈ Finset.range (N+1), if n=0 then (0:ℝ) else 1) = (N:ℝ) := by
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      simp
  unfold signedPrefix
  rw [← hcount, Finset.sum_filter, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro n _
  by_cases hn : n=0
  · subst n
    simp [allFieldGaussianCoeff]
    intro hp
    exact ((by decide : ¬ Nat.Prime 0) hp).elim
  · simp [allFieldGaussianCoeff, GaussianCenteredHistoric.centeredDedekindPrimeScore, hn]

end

theorem supplied_erh_of_backward_finite_windows
    (h : ∀ (K : Type) [Field K] [NumberField K], BackwardFiniteWindowBudget K) :
    ExtendedRiemannHypothesis.Statement :=
  supplied_erh_of_all_field_gaussian_areas (fun K _ _ => allFieldGaussian_area_of_backward_finite K (h K))

theorem supplied_erh_of_backward_prefix_windows
    (h : ∀ (K : Type) [Field K] [NumberField K], BackwardPrefixWindowBudget K) :
    ExtendedRiemannHypothesis.Statement :=
  supplied_erh_of_all_field_gaussian_areas (fun K _ _ => allFieldGaussian_area_of_backward_prefix K (h K))

end FieldTarget

#print axioms FieldTarget.backward_window_summable
#print axioms FieldTarget.backward_area_le_of_continuous_upper
#print axioms FieldTarget.backwardFiniteUpper_continuous
#print axioms FieldTarget.backward_finite_area_upper
#print axioms FieldTarget.allFieldGaussian_area_of_backward_finite
#print axioms FieldTarget.backwardPrefixUpper_continuous
#print axioms FieldTarget.backward_prefix_area_upper
#print axioms FieldTarget.allFieldGaussian_area_of_backward_prefix
#print axioms FieldTarget.backward_centered_prefix
#print axioms FieldTarget.supplied_erh_of_backward_finite_windows
#print axioms FieldTarget.supplied_erh_of_backward_prefix_windows
