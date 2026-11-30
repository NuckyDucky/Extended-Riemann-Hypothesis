import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.Localization.Integral

/-! An integral generator admits a nonzero conductor denominator. -/

namespace FieldTarget

open NumberField Polynomial
open scoped NumberField

noncomputable section

variable (K : Type*) [Field K] [NumberField K]

private theorem conductorExponent_pos (θ : 𝓞 K)
    (hθ : Algebra.adjoin ℚ ({((θ : 𝓞 K) : K)} : Set K) = ⊤) :
    0 < RingOfIntegers.exponent θ := by
  classical
  let A := Algebra.adjoin ℤ ({θ} : Set (𝓞 K))
  have hDenom (y : 𝓞 K) : ∃ d : ℤ, d ≠ 0 ∧ d • y ∈ A := by
    have hy : (y : K) ∈ Algebra.adjoin ℚ ({(θ : K)} : Set K) := hθ ▸ by trivial
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hy
    obtain ⟨P, hP⟩ := hy
    let q := IsLocalization.integerNormalization (nonZeroDivisors ℤ) P
    obtain ⟨d, hd, hq⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) P
    refine ⟨d, mem_nonZeroDivisors_iff_ne_zero.mp hd, ?_⟩
    have hMaps : (algebraMap ℚ K).comp (algebraMap ℤ ℚ) =
        (algebraMap (𝓞 K) K).comp (algebraMap ℤ (𝓞 K)) :=
      (IsScalarTower.algebraMap_eq ℤ ℚ K).symm.trans (IsScalarTower.algebraMap_eq ℤ (𝓞 K) K)
    have hEval : aeval θ q = d • y := by
      apply RingOfIntegers.coe_injective
      have hP' : aeval (algebraMap (𝓞 K) K θ) P = algebraMap (𝓞 K) K y := hP
      rw [map_aeval_eq_aeval_map hMaps, show q.map (algebraMap ℤ ℚ) = d • P from hq,
        map_zsmul, hP', map_zsmul]
    rw [← hEval]
    exact aeval_mem_adjoin_singleton ℤ θ
  let b := RingOfIntegers.basis K
  let ι := Module.Free.ChooseBasisIndex ℤ (𝓞 K)
  let : Fintype ι := Fintype.ofFinite _
  choose d hd0 hd using fun i : ι ↦ hDenom (b i)
  let D : ℤ := ∏ i : ι, d i
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hd0 i
  have hAll (y : 𝓞 K) : D • y ∈ A := by
    rw [← b.sum_repr y, Finset.smul_sum]
    apply Subalgebra.sum_mem
    intro i _
    obtain ⟨q, hq⟩ : d i ∣ D := Finset.dvd_prod_of_mem d (Finset.mem_univ i)
    rw [smul_comm D (b.repr y i), hq, mul_comm (d i) q, mul_smul]
    exact A.smul_mem (A.smul_mem (hd i) q) (b.repr y i)
  have hC : D ∈ (conductor ℤ θ).under ℤ := by
    change algebraMap ℤ (𝓞 K) D ∈ conductor ℤ θ
    apply mem_conductor_iff.mpr
    intro y
    simpa only [Algebra.smul_def] using hAll y
  have hCne : (conductor ℤ θ).under ℤ ≠ ⊥ := by
    intro h
    rw [h, Ideal.mem_bot] at hC
    exact hD hC
  exact Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hCne)

/-- Every number field has an integral element for the eventual
Kummer–Dedekind comparison. -/
theorem exists_integral_element_exponent_pos : ∃ θ : 𝓞 K, 0 < RingOfIntegers.exponent θ := by
  obtain ⟨x, hx⟩ := Field.exists_primitive_element ℚ K
  obtain ⟨d, hd⟩ := IsIntegral.exists_multiple_integral_of_isLocalization (Rₘ := ℚ)
    (nonZeroDivisors ℤ) x (Algebra.IsIntegral.isIntegral x)
  let θ : 𝓞 K := ⟨(d : ℤ) • x, hd⟩
  have hd0 : (d : ℤ) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp d.property
  have hdQ : algebraMap ℤ ℚ (d : ℤ) ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective ℤ ℚ)).mpr hd0
  have hAdjoin : IntermediateField.adjoin ℚ ({(θ : K)} : Set K) = ⊤ := by
    change IntermediateField.adjoin ℚ ({(d : ℤ) • x} : Set K) = ⊤
    rw [Algebra.smul_def, mul_comm (algebraMap ℤ K (d : ℤ)) x,
      IsScalarTower.algebraMap_apply ℤ ℚ K,
      IntermediateField.adjoin_simple_mul_algebraMap x _ hdQ, hx]
  refine ⟨θ, conductorExponent_pos K θ ?_⟩
  have hAlg := congrArg IntermediateField.toSubalgebra hAdjoin
  rwa [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (IsAlgebraic.of_finite ℚ _)] at hAlg

#print axioms exists_integral_element_exponent_pos

end
end FieldTarget
