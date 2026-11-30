import DedekindRelativePrimeArea
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-! The relative prime-area test needs holomorphy only to the right of
the critical line. An abelian base supplies a nonvanishing denominator on
that half-plane, including the analytic value at one. -/

namespace FieldTarget

open ArtinPrimitiveRootsConjecture Complex NumberField
open scoped ComplexConjugate
open private cyclotomicFiniteEulerDenominator_differentiable from DedekindCyclotomicContinuation
open private abelian_entire_factor commutator_fixedField_isAbelian from DedekindSolvableQuotient

noncomputable section

private theorem cyclotomic_regularization_ne_zero (m : ℕ) [NeZero m]
    (hD : ∀ χ : DirichletCharacter ℂ m, StripZerosOnLine χ.LFunction)
    {Z R : ℂ → ℂ} (hZ : IsDedekindZeta (CyclotomicField m ℚ) Z)
    (hRd : Differentiable ℂ R) (hR : ∀ s ≠ 1, R s = (s - 1) * Z s)
    {w : ℂ} (hw : 1 / 2 < w.re) : R w ≠ 0 := by
  classical
  let : Fintype (DirichletCharacter ℂ m) := Fintype.ofFinite _
  let chars : Finset (DirichletCharacter ℂ m) := Finset.univ.erase 1
  let N (s : ℂ) : ℂ := DirichletCharacter.LFunctionTrivChar₁ m s *
    ∏ χ ∈ chars, χ.LFunction s
  have hChar (χ : DirichletCharacter ℂ m) (h : χ ≠ 1 ∨ w ≠ 1) : χ.LFunction w ≠ 0 := by
    rcases lt_or_ge w.re 1 with hlt | hge
    · exact fun hz ↦ (ne_of_gt hw) (hD χ w (by linarith) hlt hz)
    · exact χ.LFunction_ne_zero_of_one_le_re h hge
  have hTriv : DirichletCharacter.LFunctionTrivChar₁ m w ≠ 0 := by
    by_cases hw₁ : w = 1
    · rw [hw₁]
      exact DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero m
    · rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hw₁]
      exact mul_ne_zero (sub_ne_zero.mpr hw₁) (hChar 1 (Or.inr hw₁))
  have hN : N w ≠ 0 := mul_ne_zero hTriv (Finset.prod_ne_zero_iff.mpr fun χ hχ ↦
    hChar χ (Or.inl (Finset.mem_erase.mp hχ).1))
  have hNd : Differentiable ℂ N := (DirichletCharacter.differentiable_LFunctionTrivChar₁ m).mul
    (Differentiable.fun_finsetProd fun χ hχ ↦ χ.differentiable_LFunction (Finset.mem_erase.mp hχ).1)
  have hEq : (fun s ↦ cyclotomicFiniteEulerDenominator m s * R s) = N := by
    apply Continuous.ext_on (dense_compl_singleton (1 : ℂ))
      ((cyclotomicFiniteEulerDenominator_differentiable m).continuous.mul hRd.continuous) hNd.continuous
    intro s hs
    have hs₁ : s ≠ 1 := hs
    have hsplit := Finset.mul_prod_erase Finset.univ (fun χ : DirichletCharacter ℂ m ↦ χ.LFunction s)
      (Finset.mem_univ (1 : DirichletCharacter ℂ m))
    change cyclotomicFiniteEulerDenominator m s * R s = N s
    rw [hR s hs₁]
    calc
      _ = (s - 1) * (cyclotomicFiniteEulerDenominator m s * Z s) := by ring
      _ = N s := by
        rw [cyclotomic_continuation_eq_dirichlet_product m hZ hs₁, ← hsplit]
        simp only [N, chars, DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs₁,
          DirichletCharacter.LFunctionTrivChar, mul_assoc]
  intro hz
  apply hN
  rw [← hEq]
  change cyclotomicFiniteEulerDenominator m w * R w = 0
  rw [hz, mul_zero]

/-- The rational Dirichlet input clears the entire right half-plane of
an abelian field's pole-removed zeta, with the value at one included. -/
theorem dedekind_regularization_ne_zero_of_dirichlet_of_abelian
    (K : Type*) [Field K] [NumberField K] [IsAbelianGalois ℚ K]
    (hD : ∀ (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m), StripZerosOnLine χ.LFunction)
    {Z R : ℂ → ℂ} (hZ : IsDedekindZeta K Z)
    (hRd : Differentiable ℂ R) (hR : ∀ s ≠ 1, R s = (s - 1) * Z s)
    {w : ℂ} (hw : 1 / 2 < w.re) : R w ≠ 0 := by
  obtain ⟨m, hm, ⟨ι⟩⟩ := cyclotomicEmbedding_of_abelian_numberField K
  let : NeZero m := ⟨hm.ne'⟩
  let C := CyclotomicField m ℚ
  let F : IntermediateField ℚ C := ι.fieldRange
  let e : K ≃ₐ[ℚ] F := AlgEquiv.ofBijective ι.rangeRestrict
    ⟨RingHom.injective _, AlgHom.rangeRestrict_surjective _⟩
  let : IsCyclotomicExtension {m} ℚ C := CyclotomicField.isCyclotomicExtension m ℚ
  let : IsAbelianGalois ℚ C := IsCyclotomicExtension.isAbelianGalois {m} ℚ C
  have hF : IsDedekindZeta F Z := (isDedekindZeta_iff_of_ringEquiv e.toRingEquiv Z).mp hZ
  obtain ⟨ZC, hZd, hZs⟩ := DedekindZetaZeroFree.AbelianQuotient.zetaContinuation C
  have hC : IsDedekindZeta C ZC := ⟨hZd, hZs⟩
  obtain ⟨g, hgd, hg⟩ := abelian_entire_factor F C (fun σ τ ↦ mul_comm' σ τ) hF hC
  obtain ⟨RC, hRCd, hRC⟩ := exists_entire_dedekind_regularization hC
  have hEq : RC = fun s ↦ g s * R s := by
    apply Continuous.ext_on (dense_compl_singleton (1 : ℂ)) hRCd.continuous
      (hgd.continuous.mul hRd.continuous)
    intro s hs
    have hs₁ : s ≠ 1 := hs
    change RC s = g s * R s
    rw [hRC s hs₁, hR s hs₁, hg s hs₁]
    ring
  intro hz
  apply cyclotomic_regularization_ne_zero m (hD m) hC hRCd hRC hw
  rw [hEq]
  change g w * R w = 0
  rw [hz, mul_zero]

/-- Cancel the two pole-removing factors. If the lower regularization
is nonzero on the right half-plane, the quotient is holomorphic there. -/
theorem dedekindZetaRH_of_relative_prime_area_of_base_regularized_ne_zero
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L]
    {ZK RK : ℂ → ℂ} (hK : IsDedekindZeta K ZK) (hRKd : Differentiable ℂ RK)
    (hRK : ∀ s ≠ 1, RK s = (s - 1) * ZK s)
    (hKne : ∀ s : ℂ, 1 / 2 < s.re → RK s ≠ 0) (hArea : RelativeDedekindPrimeArea K L) :
    DedekindZetaRH L := by
  obtain ⟨ZL, hL, hReflect⟩ := exists_dedekind_continuation_with_reflection L
  obtain ⟨RL, hRLd, hRL⟩ := exists_entire_dedekind_regularization hL
  let g (s : ℂ) : ℂ := RL s / RK s
  have hg : AnalyticOnNhd ℂ g {s | 1 / 2 < s.re} := fun s hs ↦
    (hRLd.analyticAt s).div (hRKd.analyticAt s) (hKne s hs)
  have hProd (s : ℂ) (hs : 1 < s.re) : ZL s = g s * ZK s := by
    have hs₁ : s ≠ 1 := by rintro rfl; norm_num at hs
    have hZK : ZK s ≠ 0 := fun hz ↦ hKne s (by linarith) (by rw [hRK s hs₁, hz, mul_zero])
    change ZL s = RL s / RK s * ZK s
    rw [hRL s hs₁, hRK s hs₁, mul_div_mul_left _ _ (sub_ne_zero.mpr hs₁), div_mul_cancel₀ _ hZK]
  apply (dedekindZetaRH_iff_strip hL).mpr
  have hRight (w : ℂ) (hlo : 1 / 2 < w.re) (hhi : w.re < 1) (hz : ZL w = 0) : False := by
    have hw : w ≠ 1 := by rintro rfl; norm_num at hhi
    apply dedekindRelativeFactor_nonzero_right_of_cofinal_areas_of_analytic K L hK hL hg hProd
      hArea hlo hhi
    change RL w / RK w = 0
    rw [hRL w hw, hz, mul_zero, zero_div]
  intro w hlo hhi hz
  apply le_antisymm (le_of_not_gt (fun hw ↦ hRight w hw hhi hz))
  by_contra! hw
  have hre : (1 - conj w).re = 1 - w.re := by simp
  exact hRight (1 - conj w) (by rw [hre]; linarith) (by rw [hre]; linarith) (hReflect w hlo hhi hz)

/-- The commutator-fixed field supplies the denominator for any rational
Galois field once rational Dirichlet GRH is supplied. -/
theorem dedekindZetaRH_of_dirichlet_and_galois_commutator_prime_area
    (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    (hD : ∀ (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m), StripZerosOnLine χ.LFunction)
    (hArea : RelativeDedekindPrimeArea (IntermediateField.fixedField (commutator (L ≃ₐ[ℚ] L))) L) :
    DedekindZetaRH L := by
  let F := IntermediateField.fixedField (commutator (L ≃ₐ[ℚ] L))
  let : IsAbelianGalois ℚ F := commutator_fixedField_isAbelian ℚ L
  obtain ⟨Z, hZd, hZs⟩ := DedekindZetaZeroFree.AbelianQuotient.zetaContinuation F
  have hZ : IsDedekindZeta F Z := ⟨hZd, hZs⟩
  obtain ⟨R, hRd, hR⟩ := exists_entire_dedekind_regularization hZ
  exact dedekindZetaRH_of_relative_prime_area_of_base_regularized_ne_zero F L hZ hRd hR
    (fun _ hw ↦ dedekind_regularization_ne_zero_of_dirichlet_of_abelian F hD hZ hRd hR hw) hArea

/-- Rational Dirichlet GRH and the relative area estimates on nonabelian
rational Galois fields suffice for Dedekind RH for every number field. -/
theorem dedekindZetaRH_of_dirichlet_and_nonabelian_relative_split_areas
    (hD : ∀ (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m), StripZerosOnLine χ.LFunction)
    (hArea : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      ¬ IsAbelianGalois ℚ L →
        let F := IntermediateField.fixedField (commutator (L ≃ₐ[ℚ] L))
        DyadicPrimeWindow.CofinalPositiveCellArea
          (fun m ↦ centeredSplitPrimeCellScore L m - centeredSplitPrimeCellScore F m))
    (K : Type*) [Field K] [NumberField K] : DedekindZetaRH K := by
  classical
  apply dedekindZetaRH_of_all_galois_over_rat _ K
  intro L _ _ _
  by_cases hab : IsAbelianGalois ℚ L
  · let : IsAbelianGalois ℚ L := hab
    exact dedekindZetaRH_of_dirichlet_of_abelian hD L
  · let F := IntermediateField.fixedField (commutator (L ≃ₐ[ℚ] L))
    let : IsAbelianGalois ℚ F := commutator_fixedField_isAbelian ℚ L
    exact dedekindZetaRH_of_dirichlet_and_galois_commutator_prime_area L hD
      ((relativeDedekindPrimeArea_iff_splitDifference F L).mpr (hArea L hab))

#print axioms cyclotomic_regularization_ne_zero
#print axioms dedekind_regularization_ne_zero_of_dirichlet_of_abelian
#print axioms dedekindZetaRH_of_relative_prime_area_of_base_regularized_ne_zero
#print axioms dedekindZetaRH_of_dirichlet_and_galois_commutator_prime_area
#check @dedekindZetaRH_of_dirichlet_and_nonabelian_relative_split_areas
#print axioms dedekindZetaRH_of_dirichlet_and_nonabelian_relative_split_areas

end
end FieldTarget
