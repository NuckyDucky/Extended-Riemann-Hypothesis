import DedekindRelativeGaloisArea
import RampWindowPoleData

/-! The theta-lift cutoff for relative Dedekind zeta. All prime powers enter
with the actual difference of their ideal von Mangoldt masses. -/

namespace FieldTarget

open ArtinPrimitiveRootsConjecture Complex Filter NumberField RampPrimeWindow Set
open scoped ArithmeticFunction.vonMangoldt ComplexConjugate NumberField Topology
open private relativeCoeff relativeCoeff_hasSum from DedekindRelativePrimeArea
open private commutator_fixedField_isAbelian from DedekindSolvableQuotient

noncomputable section

variable (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L]

def relativeRampWeight (n : ℕ) : ℝ :=
  if IsPrimePow n then
    (residueDegreeMass L n.minFac (Nat.log n.minFac n) : ℝ) -
      (residueDegreeMass K n.minFac (Nat.log n.minFac n) : ℝ)
  else 0

theorem relativeRampWeight_primePower {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    relativeRampWeight K L (p ^ k) = (residueDegreeMass L p k : ℝ) - (residueDegreeMass K p k : ℝ) := by
  have hpp : IsPrimePow (p ^ k) := (isPrimePow_nat_iff _).mpr ⟨p, k, hp, hk, rfl⟩
  rw [relativeRampWeight, ite_eq_left hpp, hp.pow_minFac hk.ne', Nat.log_pow hp.one_lt]

/-- The signs in the ramp are the actual local degrees of the two fields. -/
theorem relativeRampWeight_unramified_primePower [IsGalois ℚ K] [IsGalois ℚ L]
    {p k : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hK : ¬ (p : ℤ) ∣ discr K) (hL : ¬ (p : ℤ) ∣ discr L) :
    relativeRampWeight K L (p ^ k) =
      (if (Ideal.span ({(p : ℤ)} : Set ℤ)).inertiaDegIn (𝓞 L) ∣ k then (Module.finrank ℚ L : ℝ) else 0) -
      (if (Ideal.span ({(p : ℤ)} : Set ℤ)).inertiaDegIn (𝓞 K) ∣ k then (Module.finrank ℚ K : ℝ) else 0) := by
  rw [relativeRampWeight_primePower K L hp hk, residueDegreeMass_of_unramified_galois_prime K hp hK,
    residueDegreeMass_of_unramified_galois_prime L hp hL]
  split_ifs <;> simp

theorem relativeRampWeight_bounded (n : ℕ) :
    |relativeRampWeight K L n| ≤ (Module.finrank ℚ L : ℝ) + (Module.finrank ℚ K : ℝ) := by
  by_cases hn : IsPrimePow n
  · obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp hn
    rw [relativeRampWeight_primePower K L hp hk]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
    exact add_le_add (by exact_mod_cast residueDegreeMass_le_finrank L hp k)
      (by exact_mod_cast residueDegreeMass_le_finrank K hp k)
  · rw [relativeRampWeight, ite_eq_right hn, abs_zero]
    positivity

theorem relativeRamp_coefficients (n : ℕ) :
    coefficients (relativeRampWeight K L) n = -relativeCoeff K L n := by
  by_cases h : IsPrimePow n
  · simp only [coefficients, relativeRampWeight, ArithmeticFunction.vonMangoldt_apply, relativeCoeff,
      numberFieldMangoldt, ite_eq_left h, ofReal_mul, ofReal_sub]
    ring
  · simp [coefficients, relativeRampWeight, ArithmeticFunction.vonMangoldt_apply, relativeCoeff,
      numberFieldMangoldt, h]

private def zetaContinuation : ℂ → ℂ := (exists_dedekind_continuation_with_reflection K).choose

private theorem zetaContinuation_spec : IsDedekindZeta K (zetaContinuation K) ∧
    ∀ w : ℂ, 0 < w.re → w.re < 1 → zetaContinuation K w = 0 → zetaContinuation K (1 - conj w) = 0 :=
  (exists_dedekind_continuation_with_reflection K).choose_spec

private def regularization : ℂ → ℂ :=
  (exists_entire_dedekind_regularization (zetaContinuation_spec K).1).choose

private theorem regularization_spec : Differentiable ℂ (regularization K) ∧
    ∀ w ≠ 1, regularization K w = (w - 1) * zetaContinuation K w :=
  (exists_entire_dedekind_regularization (zetaContinuation_spec K).1).choose_spec

private theorem regularization_one : regularization K 1 = (dedekindZeta_residue K : ℂ) := by
  have hIn : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝[>] 1) (𝓝 (1 : ℂ)) := by
    simpa only [ofReal_one] using
      (continuous_ofReal.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hLim := ((regularization_spec K).1 1).continuousAt.tendsto.comp hIn
  apply tendsto_nhds_unique hLim
  apply (tendsto_sub_one_mul_dedekindZeta_nhdsGT K).congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hxre : 1 < (x : ℂ).re := by simpa using hx
  have hx1 : (x : ℂ) ≠ 1 := by rintro h; rw [h] at hxre; norm_num at hxre
  change _ = regularization K (x : ℂ)
  rw [(regularization_spec K).2 _ hx1, (zetaContinuation_spec K).1.2 _ hxre]

private def relativeFactor (s : ℂ) : ℂ := regularization L s / regularization K s

/-- The linear term is the difference of the logarithmic derivatives at one. -/
def relativeRampCenter : ℝ := (-logDeriv (relativeFactor K L) 1).re

def RelativeDedekindRampArea : Prop :=
  CofinalCenteredRampArea (relativeRampWeight K L) (relativeRampCenter K L)

private theorem relativeRampFactor_analytic
    (hKne : ∀ s : ℂ, 1 / 2 < s.re → regularization K s ≠ 0) :
    AnalyticOnNhd ℂ (relativeFactor K L) {s | 1 / 2 < s.re} := fun s hs ↦
  (((regularization_spec L).1).analyticAt s).div
    (((regularization_spec K).1).analyticAt s) (hKne s hs)

private theorem relativeRampFactor_hasSum
    (hKne : ∀ s : ℂ, 1 / 2 < s.re → regularization K s ≠ 0)
    (s : ℂ) (hs : 1 < s.re) :
    LSeriesHasSum (coefficients (relativeRampWeight K L)) s (-logDeriv (relativeFactor K L) s) := by
  let H := relativeFactor K L
  have hK := (zetaContinuation_spec K).1
  have hL := (zetaContinuation_spec L).1
  have hProd (s : ℂ) (hs : 1 < s.re) : zetaContinuation L s = H s * zetaContinuation K s := by
    have hs1 : s ≠ 1 := by rintro rfl; norm_num at hs
    have hZK : zetaContinuation K s ≠ 0 := by
      rw [hK.2 s hs]
      exact (dedekindZeta_ne_zero_and_numberFieldMangoldt_hasSum K hs).1
    change zetaContinuation L s = regularization L s / regularization K s * zetaContinuation K s
    rw [(regularization_spec L).2 s hs1, (regularization_spec K).2 s hs1,
      mul_div_mul_left _ _ (sub_ne_zero.mpr hs1), div_mul_cancel₀ _ hZK]
  rw [show coefficients (relativeRampWeight K L) = -relativeCoeff K L from
    funext (relativeRamp_coefficients K L)]
  exact (relativeCoeff_hasSum K L hK hL (relativeRampFactor_analytic K L hKne) hProd hs).neg

private theorem dedekindZetaRH_of_relativeRampFactor_ne_zero_right
    (hnonzero : ∀ w : ℂ, 1 / 2 < w.re → w.re < 1 → relativeFactor K L w ≠ 0) :
    DedekindZetaRH L := by
  have hRight (w : ℂ) (hlo : 1 / 2 < w.re) (hhi : w.re < 1) (hz : zetaContinuation L w = 0) : False := by
    have hw1 : w ≠ 1 := by rintro rfl; norm_num at hhi
    apply hnonzero w hlo hhi
    change regularization L w / regularization K w = 0
    rw [(regularization_spec L).2 w hw1, hz, mul_zero, zero_div]
  apply (dedekindZetaRH_iff_strip (zetaContinuation_spec L).1).mpr
  intro w hlo hhi hz
  apply le_antisymm (le_of_not_gt (fun hw ↦ hRight w hw hhi hz))
  by_contra! hw
  have hre : (1 - conj w).re = 1 - w.re := by simp
  exact hRight (1 - conj w) (by rw [hre]; linarith) (by rw [hre]; linarith)
    ((zetaContinuation_spec L).2 w hlo hhi hz)

theorem dedekindZetaRH_of_relative_ramp_area_of_base_regularized_ne_zero
    (hKne : ∀ s : ℂ, 1 / 2 < s.re → regularization K s ≠ 0)
    (hArea : RelativeDedekindRampArea K L) : DedekindZetaRH L := by
  let H := relativeFactor K L
  have hH := relativeRampFactor_analytic K L hKne
  have hOne : H 1 ≠ 0 := by
    apply div_ne_zero _ (hKne 1 (by norm_num))
    rw [regularization_one]
    exact_mod_cast dedekindZeta_residue_ne_zero L
  have hAbove (s : ℂ) (hs : 1 < s.re) : H s ≠ 0 := by
    have hs1 : s ≠ 1 := by rintro rfl; norm_num at hs
    apply div_ne_zero _ (hKne s (by linarith))
    rw [(regularization_spec L).2 s hs1, (zetaContinuation_spec L).1.2 s hs]
    exact mul_ne_zero (sub_ne_zero.mpr hs1) (dedekindZeta_ne_zero_and_numberFieldMangoldt_hasSum L hs).1
  have hSeries := relativeRampFactor_hasSum K L hKne
  have hC := center_eq_of_hasSum (hH 1 (by norm_num)) hOne hSeries
  apply dedekindZetaRH_of_relativeRampFactor_ne_zero_right K L
  intro w hlo hhi
  exact nonzero_right_of_cofinal_ramp_areas
    (B := (Module.finrank ℚ L : ℝ) + (Module.finrank ℚ K : ℝ) + 1)
    (by positivity) (fun n ↦ (relativeRampWeight_bounded K L n).trans (by linarith))
    hH hOne hAbove hC hSeries hArea hlo hhi

private theorem dedekind_relative_ramp_of_commutator_area (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    (hD : ∀ (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m), StripZerosOnLine χ.LFunction)
    (hArea : RelativeDedekindRampArea (IntermediateField.fixedField (commutator (L ≃ₐ[ℚ] L))) L) :
    DedekindZetaRH L := by
  let F := IntermediateField.fixedField (commutator (L ≃ₐ[ℚ] L))
  let : IsAbelianGalois ℚ F := commutator_fixedField_isAbelian ℚ L
  exact dedekindZetaRH_of_relative_ramp_area_of_base_regularized_ne_zero F L
    (fun s hs ↦ dedekind_regularization_ne_zero_of_dirichlet_of_abelian F hD (zetaContinuation_spec F).1
      (regularization_spec F).1 (regularization_spec F).2 hs) hArea

theorem dedekindZetaRH_of_dirichlet_and_nonabelian_relative_ramp_areas
    (hD : ∀ (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m), StripZerosOnLine χ.LFunction)
    (hArea : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      ¬ IsAbelianGalois ℚ L →
      RelativeDedekindRampArea (IntermediateField.fixedField (commutator (L ≃ₐ[ℚ] L))) L)
    (K : Type*) [Field K] [NumberField K] : DedekindZetaRH K := by
  classical
  apply dedekindZetaRH_of_all_galois_over_rat _ K
  intro L _ _ _
  by_cases hab : IsAbelianGalois ℚ L
  · let : IsAbelianGalois ℚ L := hab
    exact dedekindZetaRH_of_dirichlet_of_abelian hD L
  · exact dedekind_relative_ramp_of_commutator_area L hD (hArea L hab)

#print axioms relativeRampWeight_unramified_primePower
#print axioms relativeRampWeight_bounded
#print axioms relativeRamp_coefficients
#print axioms regularization_one
#print axioms dedekindZetaRH_of_relative_ramp_area_of_base_regularized_ne_zero
#check @dedekindZetaRH_of_dirichlet_and_nonabelian_relative_ramp_areas
#print axioms dedekindZetaRH_of_dirichlet_and_nonabelian_relative_ramp_areas

end
end FieldTarget
