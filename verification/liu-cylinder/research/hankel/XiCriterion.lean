import XiArea
import XiGrid
import XiKernel

/-! The one-sided area criterion for the signed tent. A cofinal grid
estimate suffices. The starts may depend on the exponent and the field. -/
noncomputable section
namespace XiTent
open FieldTarget FieldTarget.NewtonReview NumberField ArtinPrimitiveRootsConjecture
open SquareTest SquareTest.SpectralReview SquareTest.PrimeExpansion XiTail MeasureTheory Set

variable (K : Type) [Field K] [NumberField K]

theorem criterion (h : AreaWindows (Z K)) : Weighted.Criterion weight K rest := by
  obtain ⟨F,hF,he⟩ := PaintBlock.entire_solution K
  refine ⟨F,hF,he,?_⟩
  intro θ ht ht' R
  let a := max 1000 R + 1
  have ha : 1000 ≤ a := by dsimp [a]; linarith [le_max_left (1000:ℝ) R]
  have hl : R < a := by dsimp [a]; linarith [le_max_right (1000:ℝ) R]
  obtain ⟨C,hC,hg⟩ := growth K
  exact ⟨a,hl,moment (Z K) a,series K hF he (continuous_Z K).measurable hg ha,
    ordersArea (Z K) (continuous_Z K) C hC hg h θ a ht ht' ha⟩

theorem field_of_area (h : AreaWindows (Z K)) : DedekindZetaRH K :=
  Weighted.field weight K rest analytic_rest (criterion K h)

theorem monotone_area {P : ℝ → ℝ} (hp : Continuous P)
    (hle : ∀ u : ℝ, Z K u ≤ P (Real.exp u))
    (hw : AreaWindows (fun u => P (Real.exp u))) : AreaWindows (Z K) := by
  intro θ ht ht' η he B
  obtain ⟨U,hu,h⟩ := hw θ ht ht' η he B
  refine ⟨U,hu,le_trans ?_ h⟩
  have hc := continuous_Z K
  apply setIntegral_mono_on _ _ measurableSet_Icc
  · intro u _
    exact mul_le_mul_of_nonneg_right (max_le_max (hle u) le_rfl) (Real.exp_pos _).le
  all_goals apply Continuous.integrableOn_Icc; fun_prop

def GridBound (P : ℝ → ℝ) : Prop :=
  ∀ θ : ℝ, 1/2 < θ → θ < 1 → ∀ η : ℝ, 0 < η → ∀ N : ℕ,
    ∃ n ≥ max N 2, gridSum P θ n ≤ (n:ℝ)^η

def UnitBound (P : ℝ → ℝ) : Prop :=
  ∀ θ : ℝ, 1/2 < θ → θ < 1 → ∀ N : ℕ,
    ∃ n ≥ max N 2, gridSum P θ n ≤ 1

theorem unit_iff_grid (P : ℝ → ℝ) : UnitBound P ↔ GridBound P := by
  constructor
  · intro h θ ht ht' η he N
    obtain ⟨n,hn,hn'⟩ := h θ ht ht' N
    exact ⟨n,hn,hn'.trans (Real.one_le_rpow (by exact_mod_cast (show 1 ≤ n by omega)) he.le)⟩
  intro h θ ht ht' N
  let t := (θ+1/2)/2
  have ht₀ : 1/2 < t := by unfold t; linarith
  have ht₁ : t < θ := by unfold t; linarith
  obtain ⟨n,hn,hg⟩ := h t ht₀ (lt_trans ht₁ ht') (θ-t) (by linarith) N
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0:ℝ) < n := by linarith
  have hd : 0 < (n:ℝ)^(θ-t) := by positivity
  refine ⟨n,hn,(mul_le_mul_iff_left₀ hd).mp ?_⟩
  rw [one_mul]
  refine le_trans ?_ hg
  unfold gridSum
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k hk => ?_
  have hk1 : (1:ℝ) ≤ k := hn1.trans (by exact_mod_cast (Finset.mem_Ico.mp hk).1)
  have hle := Real.log_le_log hn0 (le_mul_of_one_le_right hn0.le hk1)
  rw [div_mul_eq_mul_div, mul_assoc, Real.rpow_def_of_pos hn0, ← Real.exp_add]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (by nlinarith [mul_nonneg (sub_nonneg.mpr ht₁.le) (sub_nonneg.mpr hle)]))
    (le_max_right _ _)) (Nat.cast_nonneg _)

#print axioms criterion
#print axioms field_of_area
#print axioms monotone_area
#print axioms unit_iff_grid
end XiTent
end
