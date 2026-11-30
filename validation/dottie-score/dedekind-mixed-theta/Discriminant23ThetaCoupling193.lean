import Discriminant23OrderedResidue
import Discriminant23ThetaCoupling

/-! Instantiate the cubic frame comparison on the actual reduced roots
over 193, the three-cycle prime used by the ordered residue check. -/

namespace SuperZetaResearch.Discriminant23SplitMass

open FieldTarget IsDedekindDomain NumberField Polynomial SuperZetaResearch.LiuComparison
open scoped NumberField
open private cubic cubic_map cubic_monic cubic_integral_splits
  from Discriminant23FactorialSplitMask
open private cutoff_residue_char from Discriminant23OrderedResidue

noncomputable section

local notation "O23" => (𝓞 Discriminant23GaloisField)

private theorem cubic_roots_coefficients {K : Type*} [Field K] (hSplit : (cubic K).Splits) :
    ∃ a b c : K, (cubic K).roots = {a, b, c} ∧ c = -a - b ∧
      a * b + b * c + c * a = -1 ∧ a * b * c = 1 := by
  have hDeg : (cubic K).natDegree = 3 := by
    unfold cubic
    have h₁ : ((X : K[X]) ^ 3 - X).natDegree = 3 := by
      rw [natDegree_sub_eq_left_of_natDegree_lt (by simp), natDegree_X_pow]
    rw [natDegree_sub_eq_left_of_natDegree_lt (by simp [h₁]), h₁]
  have hCard : (cubic K).roots.card = 3 := hSplit.natDegree_eq_card_roots ▸ hDeg
  obtain ⟨a, b, c, hr⟩ := Multiset.card_eq_three.mp hCard
  have hf := hSplit.eq_prod_roots_of_monic (cubic_monic K)
  rw [hr] at hf
  have hFactor : cubic K = (X - C a) * (X - C b) * (X - C c) := by
    simpa [mul_assoc] using hf
  have hExpansion :
      (X - C a) * (X - C b) * (X - C c) =
        X ^ 3 - C (a + b + c) * X ^ 2 + C (a * b + b * c + c * a) * X - C (a * b * c) := by
    simp only [map_add, map_mul]
    ring
  rw [hExpansion] at hFactor
  have h₂ := congrArg (fun f : K[X] ↦ f.coeff 2) hFactor
  have h₁ := congrArg (fun f : K[X] ↦ f.coeff 1) hFactor
  have h₀ := congrArg (fun f : K[X] ↦ f.coeff 0) hFactor
  simp only [cubic, coeff_sub, coeff_add, coeff_X_pow, coeff_X, coeff_one, coeff_C_mul, coeff_C]
    at h₂ h₁ h₀
  norm_num at h₂ h₁ h₀
  exact ⟨a, b, c, hr, by linear_combination h₂, h₁.symm, h₀.symm⟩

theorem actual_193_cubic_frame_comparison (P : HeightOneSpectrum O23)
    (hP : P.asIdeal.LiesOver (cutoffRationalPrime
      same_mod23_distinct_cubic_root_counts.2.1).asIdeal) :
    let K := O23 ⧸ P.asIdeal
    letI : P.asIdeal.IsMaximal := P.isMaximal
    letI : Field K := Ideal.Quotient.field _
    ∃ w a b c : K, w ^ 2 + w + 1 = 0 ∧ (cubic K).roots = {a, b, c} ∧
      let u := ((w - 1) * a + (w - w ^ 2) * b) / 3
      let v := ((w ^ 2 - 1) * a + (w ^ 2 - w) * b) / 3
      (∏ j : Fin 3, cubicFramePair u v
        (1 / (3 * (w ^ (j : ℕ) * u))) (1 / (3 * (w ^ (2 * (j : ℕ)) * v)))) = 23 / 27 ∧
      ∀ j : Fin 3,
        cubicFramePair u v (1 / (3 * (w ^ (j : ℕ) * u)))
          (1 / (3 * (w ^ (2 * (j : ℕ)) * v))) ≠ 0 ∧
        cubicFramePair u v (w ^ (j : ℕ) * u) (w ^ (2 * (j : ℕ)) * v) =
          if j = 0 then 1 else 0 := by
  let K := O23 ⧸ P.asIdeal
  let : P.asIdeal.IsMaximal := P.isMaximal
  let : Field K := Ideal.Quotient.field _
  let : Fact (Nat.Prime 193) := ⟨same_mod23_distinct_cubic_root_counts.2.1⟩
  let : CharP K 193 := cutoff_residue_char same_mod23_distinct_cubic_root_counts.2.1 P hP
  let z := ZMod.castHom (dvd_refl 193) K
  let w := z (84 : ZMod 193)
  have hw : w ^ 2 + w + 1 = 0 := by
    have hz : (84 : ZMod 193) ^ 2 + 84 + 1 = 0 := by decide +kernel
    simpa only [w, map_add, map_pow, map_one, map_zero] using congrArg z hz
  have h3 : (3 : K) ≠ 0 := by
    rw [← map_ofNat z]
    exact (_root_.map_ne_zero z).2 (by decide +kernel)
  have h23 : (23 : K) ≠ 0 := by
    rw [← map_ofNat z]
    exact (_root_.map_ne_zero z).2 (by decide +kernel)
  have hSplit : (cubic K).Splits := by
    rw [← cubic_map (Ideal.Quotient.mk P.asIdeal)]
    exact cubic_integral_splits.map _
  obtain ⟨a, b, c, hr, hc, hp, hq⟩ := cubic_roots_coefficients hSplit
  refine ⟨w, a, b, c, hw, hr, ?_⟩
  obtain ⟨hp', hq'⟩ := cubic_frame_products h3 hw hc hp hq
  exact ⟨positive_cubic_frame_row_product h3 hw hp' hp' hq' rfl rfl,
    fun j ↦ ⟨positive_cubic_frame_no_zero_slot h3 h23 hw hp' hp' hq' rfl rfl j,
      mixed_cubic_frame_single_slot h3 hw hp' j⟩⟩

#print axioms actual_193_cubic_frame_comparison

end

end SuperZetaResearch.Discriminant23SplitMass
