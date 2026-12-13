import MinimalCompositumSplitting
import SexticPrimeNTuples

namespace FieldTarget.MinimalCompositum

open IntermediateField PrimeHorn SuperZetaResearch.Discriminant23SplitMass
open private split_iff_inertiaDegIn from Discriminant23ContourWindow
open private inertiaDegIn_rat_eq from Discriminant23FactorialTwoCutoff

noncomputable section

def sexticAlgHom : Sextic →ₐ[ℚ] Upper :=
  (inclusion (le_sup_left : sextic ≤ upperField)).comp sexticEquiv.toAlgHom

theorem upper_has_primitive_twelfth_root : ∃ ζ : Upper, IsPrimitiveRoot ζ 12 := by
  let f : ↥cyclotomic →ₐ[ℚ] Upper := inclusion (le_sup_right : cyclotomic ≤ upperField)
  exact ⟨f _, (IsCyclotomicExtension.zeta_spec 12 ℚ ↥cyclotomic).map_of_injective f.injective⟩

def lowerInUpper : IntermediateField ℚ Upper := restrict lower_le_upper

def lowerInUpperEquiv : ↥lowerInUpper ≃ₐ[ℚ] Lower :=
  (liftAlgEquiv lowerInUpper).trans (equivOfEq (lift_restrict _))

instance lowerInUpperAbelian : IsAbelianGalois ℚ ↥lowerInUpper :=
  IsAbelianGalois.of_algHom lowerInUpperEquiv.toAlgHom

/-- The explicitly constructed quadratic-cyclotomic compositum is the actual maximal abelian field. -/
theorem lower_eq_commutator_fixedField :
    fixedField (commutator (Upper ≃ₐ[ℚ] Upper)) = lowerInUpper := by
  let H := lowerInUpper.fixingSubgroup
  let D := commutator (Upper ≃ₐ[ℚ] Upper)
  have hH : Nat.card H = 3 := by
    change Nat.card lowerInUpper.fixingSubgroup = 3
    rw [IsGalois.card_fixingSubgroup_eq_finrank lowerInUpper]
    have h := Module.finrank_mul_finrank ℚ ↥lowerInUpper Upper
    rw [lowerInUpperEquiv.toLinearEquiv.finrank_eq, lower_finrank, upper_finrank] at h
    omega
  have hle : D ≤ H := by
    have hker := AlgEquiv.ker_restrictNormalHom (F := ℚ) (K₁ := Upper) ↥lowerInUpper
    change (AlgEquiv.restrictNormalHom ↥lowerInUpper (K₁ := Upper)).ker =
      lowerInUpper.val.fieldRange.fixingSubgroup at hker
    rw [fieldRange_val] at hker
    change D ≤ lowerInUpper.fixingSubgroup
    rw [← hker]
    let : IsMulCommutative (↥lowerInUpper ≃ₐ[ℚ] ↥lowerInUpper) := ⟨lowerInUpperAbelian.is_comm⟩
    exact Abelianization.commutator_subset_ker (AlgEquiv.restrictNormalHom lowerInUpper)
  have hD_nontrivial : D ≠ ⊥ := by
    intro h
    let : IsMulCommutative (Upper ≃ₐ[ℚ] Upper) := (commutator_eq_bot_iff _).mp h
    let : IsAbelianGalois ℚ Upper := { }
    exact discriminant23_galois_nonabelian (IsAbelianGalois.of_algHom sexticAlgHom)
  have hcard : Nat.card D = 3 := by
    have hdiv := Subgroup.card_dvd_of_le hle
    rw [hH] at hdiv
    exact ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp hdiv).resolve_left
      (fun h ↦ hD_nontrivial ((Subgroup.eq_bot_iff_card D).mpr h))
  have hrev : H ≤ D := by
    have h := Subgroup.relIndex_mul_card D H
    rw [inf_eq_left.mpr hle, hcard, hH] at h
    exact Subgroup.relIndex_eq_one.mp (by omega : D.relIndex H = 1)
  rw [show commutator (Upper ≃ₐ[ℚ] Upper) = lowerInUpper.fixingSubgroup
    from le_antisymm hle hrev, IsGalois.fixedField_fixingSubgroup]

private theorem prime_away {p : ℕ} (hp : p.Prime) (hmod : p % 12 = 1) :
    ¬ p ∣ 12 ∧ ¬ p ∣ 23 ∧ ¬ p ∣ 144 := by
  have h12 : ¬ p ∣ 12 := by
    intro h
    have hle := Nat.le_of_dvd (by decide : 0 < 12) h
    have htwo := hp.two_le
    omega
  refine ⟨h12, ?_, ?_⟩
  · intro h
    have he := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 23)).mp h
    omega
  · intro h
    exact h12 (hp.dvd_of_dvd_pow (show p ∣ 12 ^ 2 from h))

private theorem prime_not_dvd_abs {p : ℕ} {d : ℤ} (h : ¬ p ∣ d.natAbs) : ¬ (p : ℤ) ∣ d := by
  intro hd
  exact h (by simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hd)

theorem good_quadratic {p : ℕ} (hp : p.Prime) (hm : p % 12 = 1) :
    ¬ (p : ℤ) ∣ NumberField.discr Quadratic := by
  apply prime_not_dvd_abs
  rw [discriminant23_quadratic_discriminant]
  exact (prime_away hp hm).2.1

theorem good_sextic {p : ℕ} (hp : p.Prime) (hm : p % 12 = 1) :
    ¬ (p : ℤ) ∣ NumberField.discr Sextic := by
  apply prime_not_dvd_abs
  rw [discriminant23_galois_discriminant_abs]
  exact fun h ↦ (prime_away hp hm).2.1 (hp.dvd_of_dvd_pow h)

theorem good_cyclotomic {p : ℕ} (hp : p.Prime) (hm : p % 12 = 1) :
    ¬ (p : ℤ) ∣ NumberField.discr ↥cyclotomic := by
  apply prime_not_dvd_abs
  rw [cyclotomic_discr_abs]
  exact (prime_away hp hm).2.2

theorem good_lower {p : ℕ} (hp : p.Prime) (hm : p % 12 = 1) :
    ¬ (p : ℤ) ∣ NumberField.discr Lower := by
  apply prime_not_dvd_abs
  rw [lower_discr_abs]
  intro h
  rcases hp.dvd_mul.mp h with h | h
  · exact (prime_away hp hm).2.1 (hp.dvd_of_dvd_pow h)
  · exact (prime_away hp hm).2.2 (hp.dvd_of_dvd_pow h)

theorem good_upper {p : ℕ} (hp : p.Prime) (hm : p % 12 = 1) :
    ¬ (p : ℤ) ∣ NumberField.discr Upper := by
  apply prime_not_dvd_abs
  rw [upper_discr_abs]
  intro h
  rcases hp.dvd_mul.mp h with h | h
  · exact (prime_away hp hm).2.1 (hp.dvd_of_dvd_pow h)
  · exact (prime_away hp hm).2.2 (hp.dvd_of_dvd_pow h)

private theorem split_cyclotomic_iff_mod_twelve {p : ℕ} (hp : p.Prime) (h12 : ¬ p ∣ 12)
    (hd : ¬ (p : ℤ) ∣ NumberField.discr ↥cyclotomic) :
    rationalPrimeSplitsCompletely ↥cyclotomic p ↔ p % 12 = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  rw [← split_iff_inertiaDegIn ↥cyclotomic hp hd, inertiaDegIn_rat_eq ↥cyclotomic hp,
    IsCyclotomicExtension.Rat.inertiaDegIn_eq_of_not_dvd (m := 12) p ↥cyclotomic h12,
    orderOf_eq_one_iff, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff']

theorem split_cyclotomic_of_mod_twelve {p : ℕ} (hp : p.Prime) (hm : p % 12 = 1) :
    rationalPrimeSplitsCompletely ↥cyclotomic p :=
  (split_cyclotomic_iff_mod_twelve hp (prime_away hp hm).1 (good_cyclotomic hp hm)).mpr hm

private theorem good_of_equiv (E F : Type*) [Field E] [NumberField E] [Field F] [NumberField F]
    (e : E ≃ₐ[ℚ] F) {p : ℕ} (h : ¬ (p : ℤ) ∣ NumberField.discr E) :
    ¬ (p : ℤ) ∣ NumberField.discr F := by rwa [← NumberField.discr_eq_discr_of_algEquiv E e]

theorem split_upper_iff_sextic_of_mod_twelve {p : ℕ} (hp : p.Prime) (hm : p % 12 = 1) :
    rationalPrimeSplitsCompletely Upper p ↔ rationalPrimeSplitsCompletely Sextic p := by
  let eS := sexticEquiv.trans sexticInUpperEquiv.symm
  let eC := cyclotomicInUpperEquiv.symm
  let : IsGalois ℚ ↥cyclotomicInUpper := IsGalois.of_algEquiv eC
  have hs := good_of_equiv Sextic ↥sexticInUpper eS (good_sextic hp hm)
  have hc := good_of_equiv ↥cyclotomic ↥cyclotomicInUpper eC (good_cyclotomic hp hm)
  rw [split_compositum_iff Upper sexticInUpper cyclotomicInUpper upper_sup hp hs hc (good_upper hp hm),
    ← split_iff_of_equiv Sextic ↥sexticInUpper eS hp (good_sextic hp hm),
    ← split_iff_of_equiv ↥cyclotomic ↥cyclotomicInUpper eC hp (good_cyclotomic hp hm)]
  exact and_iff_left (split_cyclotomic_of_mod_twelve hp hm)

theorem split_lower_iff_quadratic_of_mod_twelve {p : ℕ} (hp : p.Prime) (hm : p % 12 = 1) :
    rationalPrimeSplitsCompletely Lower p ↔ rationalPrimeSplitsCompletely Quadratic p := by
  let eQ := quadraticEquiv.trans quadraticInLowerEquiv.symm
  let eC := cyclotomicInLowerEquiv.symm
  let : Algebra.IsQuadraticExtension ℚ Quadratic := ⟨discriminant23QuadraticSubfield_finrank⟩
  let : IsGalois ℚ ↥cyclotomicInLower := IsGalois.of_algEquiv eC
  have hq := good_of_equiv Quadratic ↥quadraticInLower eQ (good_quadratic hp hm)
  have hc := good_of_equiv ↥cyclotomic ↥cyclotomicInLower eC (good_cyclotomic hp hm)
  rw [split_compositum_iff Lower quadraticInLower cyclotomicInLower lower_sup hp hq hc (good_lower hp hm),
    ← split_iff_of_equiv Quadratic ↥quadraticInLower eQ hp (good_quadratic hp hm),
    ← split_iff_of_equiv ↥cyclotomic ↥cyclotomicInLower eC hp (good_cyclotomic hp hm)]
  exact and_iff_left (split_cyclotomic_of_mod_twelve hp hm)

abbrev CommutatorField := ↥(fixedField (commutator (Upper ≃ₐ[ℚ] Upper)))

def commutatorEquiv : CommutatorField ≃ₐ[ℚ] Lower :=
  (equivOfEq lower_eq_commutator_fixedField).trans lowerInUpperEquiv

theorem split_commutator_iff_quadratic_of_mod_twelve {p : ℕ} (hp : p.Prime) (hm : p % 12 = 1) :
    rationalPrimeSplitsCompletely CommutatorField p ↔ rationalPrimeSplitsCompletely Quadratic p :=
  (split_iff_of_equiv Lower CommutatorField commutatorEquiv.symm hp (good_lower hp hm)).symm.trans
    (split_lower_iff_quadratic_of_mod_twelve hp hm)

theorem relativeGoodPrimeScore_eq_eight_signedPrimeCoefficient (P : PlaceChoices)
    {p : ℕ} (hp : p.Prime) (hm : p % 12 = 1) :
    relativeGoodPrimeScore CommutatorField Upper p = 8 * signedPrimeCoefficient P p * Real.log p := by
  let : Algebra.IsQuadraticExtension ℚ Quadratic := ⟨discriminant23QuadraticSubfield_finrank⟩
  have hc := good_of_equiv Lower CommutatorField commutatorEquiv.symm (good_lower hp hm)
  have hU := good_upper hp hm
  have hQ := good_quadratic hp hm
  have hS := good_sextic hp hm
  have hdC : Module.finrank ℚ CommutatorField = 8 := commutatorEquiv.toLinearEquiv.finrank_eq.trans lower_finrank
  have hComp : relativeGoodPrimeScore CommutatorField Upper p = 4 * relativeGoodPrimeScore Quadratic Sextic p := by
    rw [relativeGoodPrimeScore, ite_eq_left ⟨hp, hc, hU⟩,
      relativeGoodPrimeScore, ite_eq_left ⟨hp, hQ, hS⟩,
      relativeDedekindPrimeScore_of_splitTower CommutatorField Upper hp hc hU,
      relativeDedekindPrimeScore_of_splitTower Quadratic Sextic hp hQ hS,
      hdC, upper_finrank, discriminant23QuadraticSubfield_finrank, discriminant23_galois_field_finrank]
    by_cases hq : rationalPrimeSplitsCompletely Quadratic p <;>
      by_cases hs : rationalPrimeSplitsCompletely Sextic p <;>
      norm_num [split_commutator_iff_quadratic_of_mod_twelve hp hm,
        split_upper_iff_sextic_of_mod_twelve hp hm, hq, hs] <;> ring
  have hWeight : signedPrimeCoefficient P p * Real.log p = discriminant23PrimeLogWeight p := by
    rw [← sextic_path_weight P p]
    unfold signedPrimeCoefficient decodedPrimeTrace pathLogWeight
    split_ifs <;> simp
  rw [hComp, relativeGoodPrimeScore_eq_twice_classLogWeight, ← hWeight]
  ring

private theorem good_cyclotomic_of_good_upper {p : ℕ}
    (h : ¬ (p : ℤ) ∣ NumberField.discr Upper) :
    (¬ p ∣ 12) ∧ ¬ (p : ℤ) ∣ NumberField.discr ↥cyclotomic := by
  have h144 : ¬ p ∣ 144 := by
    intro hp
    apply h
    apply Int.natAbs_dvd_natAbs.mp
    rw [Int.natAbs_natCast, upper_discr_abs]
    exact dvd_mul_of_dvd_right (hp.trans (dvd_pow_self 144 (by decide : 6 ≠ 0))) _
  refine ⟨fun h12 ↦ h144 (dvd_mul_of_dvd_left h12 12), prime_not_dvd_abs ?_⟩
  simpa only [cyclotomic_discr_abs] using h144

/-- Support of both degree-weighted split terms at primes outside both discriminants. -/
theorem nonsplit_off_mod_twelve {p : ℕ} (hg : relativeGoodPrime CommutatorField Upper p)
    (hm : p % 12 ≠ 1) :
    ¬ rationalPrimeSplitsCompletely CommutatorField p ∧
      ¬ rationalPrimeSplitsCompletely Upper p := by
  have hC := good_cyclotomic_of_good_upper hg.2.2
  have hB := good_of_equiv CommutatorField Lower commutatorEquiv hg.2.1
  let e := cyclotomicInLowerEquiv.symm
  let : IsGalois ℚ ↥cyclotomicInLower := IsGalois.of_algEquiv e
  have hgC := good_of_equiv ↥cyclotomic ↥cyclotomicInLower e hC.2
  have hb : ¬ rationalPrimeSplitsCompletely CommutatorField p := by
    intro hs
    have hsB := (split_iff_of_equiv CommutatorField Lower commutatorEquiv hg.1 hg.2.1).mp hs
    have hsC := rationalPrimeSplitsCompletely_of_tower ↥cyclotomicInLower Lower hg.1 hgC hB hsB
    exact hm ((split_cyclotomic_iff_mod_twelve hg.1 hC.1 hC.2).mp
      ((split_iff_of_equiv ↥cyclotomic ↥cyclotomicInLower e hg.1 hC.2).mpr hsC))
  exact ⟨hb, fun hs ↦ hb (rationalPrimeSplitsCompletely_of_tower CommutatorField Upper
    hg.1 hg.2.1 hg.2.2 hs)⟩

open scoped Classical in
/-- The prime score is the original signed sextic coefficient with the cyclotomic support filter. -/
theorem relativeGoodPrimeScore_eq_filtered_signedPrimeCoefficient (P : PlaceChoices) (p : ℕ) :
    relativeGoodPrimeScore CommutatorField Upper p =
      if p.Prime ∧ p % 12 = 1 then 8 * signedPrimeCoefficient P p * Real.log p else 0 := by
  by_cases h : p.Prime ∧ p % 12 = 1
  · rw [ite_eq_left h]
    exact relativeGoodPrimeScore_eq_eight_signedPrimeCoefficient P h.1 h.2
  rw [ite_eq_right h]
  by_cases hg : relativeGoodPrime CommutatorField Upper p
  · have hm : p % 12 ≠ 1 := fun hm ↦ h ⟨hg.1, hm⟩
    rw [relativeGoodPrimeScore, ite_eq_left hg,
      relativeDedekindPrimeScore_of_splitTower CommutatorField Upper hg.1 hg.2.1 hg.2.2,
      ite_eq_right (nonsplit_off_mod_twelve hg hm).1]
  · rw [relativeGoodPrimeScore, ite_eq_right hg]

open Finset in
open scoped Classical in
theorem sum_relativeGoodPrimeScore_eq_eight_filtered (P : PlaceChoices) (s : Finset ℕ) :
    (∑ p ∈ s, relativeGoodPrimeScore CommutatorField Upper p) =
      8 * ∑ p ∈ s.filter (fun p ↦ p.Prime ∧ p % 12 = 1), signedPrimeCoefficient P p * Real.log p := by
  rw [Finset.sum_filter, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [relativeGoodPrimeScore_eq_filtered_signedPrimeCoefficient]
  split <;> ring

#print axioms FieldTarget.MinimalCompositum.upper_has_primitive_twelfth_root
#print axioms FieldTarget.MinimalCompositum.lower_eq_commutator_fixedField
#print axioms FieldTarget.MinimalCompositum.split_cyclotomic_of_mod_twelve
#print axioms FieldTarget.MinimalCompositum.split_upper_iff_sextic_of_mod_twelve
#print axioms FieldTarget.MinimalCompositum.split_lower_iff_quadratic_of_mod_twelve
#print axioms FieldTarget.MinimalCompositum.split_commutator_iff_quadratic_of_mod_twelve
#print axioms FieldTarget.MinimalCompositum.relativeGoodPrimeScore_eq_eight_signedPrimeCoefficient
#print axioms FieldTarget.MinimalCompositum.nonsplit_off_mod_twelve
#print axioms FieldTarget.MinimalCompositum.relativeGoodPrimeScore_eq_filtered_signedPrimeCoefficient
#print axioms FieldTarget.MinimalCompositum.sum_relativeGoodPrimeScore_eq_eight_filtered

end
end FieldTarget.MinimalCompositum
