import DedekindGaloisSplitCells
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

namespace FieldTarget

open ArtinPrimitiveRootsConjecture DyadicPrimeWindow Finset NumberField
open scoped NumberField

universe u

/-- A primitive twelfth root belongs to the commutator-fixed field. -/
theorem primitive_twelfth_root_mem_commutator_fixed (L : Type*) [Field L] [NumberField L]
    {ζ : L} (hζ : IsPrimitiveRoot ζ 12) :
    ζ ∈ IntermediateField.fixedField (commutator (L ≃ₐ[ℚ] L)) := by
  rw [IntermediateField.mem_fixedField_iff]
  intro σ hσ
  have hχ := MonoidHom.mem_ker.mp (Abelianization.commutator_subset_ker (hζ.autToPow ℚ) hσ)
  let : Fact (1 < 12) := ⟨by decide⟩
  simpa only [hχ, Units.val_one, ZMod.val_one, pow_one] using (hζ.autToPow_spec ℚ σ).symm

private theorem split_prime_residue_map (F : Type*) [Field F] [NumberField F] [IsGalois ℚ F]
    (p : ℕ) [Fact p.Prime] (hs : rationalPrimeSplitsCompletely F p) :
    Nonempty (𝓞 F →+* ZMod p) := by
  classical
  let I := Ideal.span ({((p : ℕ) : ℤ)} : Set ℤ)
  let : I.IsMaximal := Int.ideal_span_isMaximal_of_prime p
  let : I.IsPrime := Ideal.IsMaximal.isPrime inferInstance
  let : MulSemiringAction Gal(F/ℚ) (𝓞 F) := IsIntegralClosure.MulSemiringAction ℤ ℚ F (𝓞 F)
  let : IsGaloisGroup Gal(F/ℚ) ℤ (𝓞 F) := IsGaloisGroup.of_isFractionRing Gal(F/ℚ) ℤ (𝓞 F) ℚ F
  have hI : I ≠ ⊥ := by
    simp [I, (Fact.out : p.Prime).ne_zero]
  obtain ⟨Q⟩ := Ideal.nonempty_primesOver (R := ℤ) (S := 𝓞 F) I
  let : Q.val.IsPrime := Q.property.1
  let : Q.val.LiesOver I := Q.property.2
  let : Q.val.IsMaximal := Q.property.1.isMaximal (Ideal.ne_bot_of_liesOver_of_ne_bot hI Q.val)
  change (I.primesOver (𝓞 F)).ncard = Module.finrank ℚ F at hs
  have h := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn I (𝓞 F) Gal(F/ℚ)
  rw [hs, IsGalois.card_aut_eq_finrank] at h
  have hef : I.ramificationIdxIn (𝓞 F) * I.inertiaDegIn (𝓞 F) = 1 :=
    Nat.eq_of_mul_eq_mul_left Module.finrank_pos (h.trans (Nat.mul_one _).symm)
  have hf : I.inertiaDegIn (𝓞 F) = 1 :=
    Nat.eq_one_of_dvd_one ⟨I.ramificationIdxIn (𝓞 F), hef.symm.trans (Nat.mul_comm _ _)⟩
  rw [Ideal.inertiaDegIn_eq_inertiaDeg I Q.val Gal(F/ℚ), Ideal.inertiaDeg_eq_of_isMaximal I Q.val] at hf
  let A := ℤ ⧸ I
  let B := (𝓞 F) ⧸ Q.val
  let : Field A := Ideal.Quotient.field I
  let : Field B := Ideal.Quotient.field Q.val
  let e : A ≃+* B := RingEquiv.ofBijective (algebraMap A B) (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hf)
  exact ⟨((Int.quotientSpanNatEquivZMod p).toRingHom.comp e.symm.toRingHom).comp (Ideal.Quotient.mk Q.val)⟩

private theorem twelfth_root_order_in_residue (F : Type*) [Field F] [NumberField F]
    {ζ : F} (hζ : IsPrimitiveRoot ζ 12) (p : ℕ) [Fact p.Prime] (hp : 3 < p)
    (φ : 𝓞 F →+* ZMod p) : orderOf (φ ⟨ζ, hζ.isIntegral (by decide)⟩) = 12 := by
  let z : 𝓞 F := ⟨ζ, hζ.isIntegral (by decide)⟩
  have h12 : z ^ 12 = 1 := by
    apply Subtype.ext
    exact hζ.pow_eq_one
  have h6 : z ^ 6 = -1 := by
    apply Subtype.ext
    change ζ ^ 6 = -1
    have hs : (ζ ^ 6) ^ 2 = 1 := by rw [← pow_mul]; exact hζ.pow_eq_one
    exact (sq_eq_one_iff.mp hs).resolve_left (hζ.pow_ne_one_of_pos_of_lt (by decide) (by decide))
  have h4 : (z ^ 4)^2 + z ^ 4 + 1 = 0 := by
    apply Subtype.ext
    change (ζ ^ 4)^2 + ζ ^ 4 + 1 = 0
    have hc : (ζ ^ 4)^3 = 1 := by rw [← pow_mul]; exact hζ.pow_eq_one
    have hz : ζ ^ 4 - 1 ≠ 0 := sub_ne_zero.mpr (hζ.pow_ne_one_of_pos_of_lt (by decide) (by decide))
    have he : (ζ ^ 4 - 1) * ((ζ ^ 4)^2 + ζ ^ 4 + 1) = 0 := by linear_combination hc
    exact (mul_eq_zero.mp he).resolve_left hz
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro h
    exact (by omega : ¬p ≤ 2) (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp h))
  have hthree : (3 : ZMod p) ≠ 0 := by
    intro h
    exact (by omega : ¬p ≤ 3) (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 3 p).mp h))
  change orderOf (φ z) = 12
  apply orderOf_eq_of_pow_and_pow_div_prime (by decide : 0 < 12)
  · simpa only [map_pow, map_one] using congrArg φ h12
  intro q hq hq12
  have hq_le : q ≤ 12 := Nat.le_of_dvd (by decide) hq12
  have hq' : q = 2 ∨ q = 3 := by
    interval_cases q <;> (try norm_num at hq) <;> (try norm_num at hq12) <;> norm_num
  rcases hq' with rfl | rfl
  · intro he
    change (φ z) ^ 6 = 1 at he
    have hh := congrArg φ h6
    simp only [map_pow, map_neg, map_one, he] at hh
    apply htwo
    linear_combination hh
  · intro he
    change (φ z) ^ 4 = 1 at he
    have hh := congrArg φ h4
    simp only [map_add, map_pow, map_one, map_zero, he, one_pow] at hh
    apply hthree
    linear_combination hh

/-- Outside characteristics two and three, a completely split prime must be 1 mod 12. -/
theorem split_prime_mod_twelve_eq_one (F : Type*) [Field F] [NumberField F] [IsGalois ℚ F]
    {ζ : F} (hζ : IsPrimitiveRoot ζ 12) {p : ℕ} (hprime : p.Prime) (hp : 3 < p)
    (hs : rationalPrimeSplitsCompletely F p) : p % 12 = 1 := by
  let : Fact p.Prime := ⟨hprime⟩
  obtain ⟨φ⟩ := split_prime_residue_map F p hs
  let z : 𝓞 F := ⟨ζ, hζ.isIntegral (by decide)⟩
  have horder : orderOf (φ z) = 12 := twelfth_root_order_in_residue F hζ p hp φ
  have hnonzero : φ z ≠ 0 := by
    intro h
    rw [h, orderOf_zero] at horder
    omega
  have hdvd := ZMod.orderOf_dvd_card_sub_one hnonzero
  rw [horder] at hdvd
  obtain ⟨k, hk⟩ := hdvd
  omega

/-- Both the upper split set and the commutator-fixed split set obey the congruence. -/
theorem nonsplit_in_commutator_tower_of_mod_twelve_ne_one
    (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]
    {ζ : L} (hζ : IsPrimitiveRoot ζ 12) {p : ℕ} (hprime : p.Prime) (hp : 3 < p)
    (hmod : p % 12 ≠ 1) :
    ¬rationalPrimeSplitsCompletely (IntermediateField.fixedField (commutator (L ≃ₐ[ℚ] L))) p ∧
    ¬rationalPrimeSplitsCompletely L p := by
  let B := IntermediateField.fixedField (commutator (L ≃ₐ[ℚ] L))
  let : IsGalois ℚ B := by dsimp [B]; infer_instance
  let z : B := ⟨ζ, primitive_twelfth_root_mem_commutator_fixed L hζ⟩
  have hz : IsPrimitiveRoot z 12 := by
    apply IsPrimitiveRoot.of_map_of_injective (f := B.val) hζ B.val.injective
  exact ⟨fun hb ↦ hmod (split_prime_mod_twelve_eq_one B hz hprime hp hb),
    fun hl ↦ hmod (split_prime_mod_twelve_eq_one L hζ hprime hp hl)⟩

/-- The finite sextic overlap at 47 and 59 has neither prime in either split set upstairs. -/
theorem primes_47_and_59_nonsplit_in_commutator_tower
    (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]
    {ζ : L} (hζ : IsPrimitiveRoot ζ 12) :
    ∀ p ∈ ({47, 59} : Finset ℕ),
      ¬rationalPrimeSplitsCompletely (IntermediateField.fixedField (commutator (L ≃ₐ[ℚ] L))) p ∧
      ¬rationalPrimeSplitsCompletely L p := by
  intro p hp
  simp only [mem_insert, mem_singleton] at hp
  rcases hp with rfl | rfl <;>
    exact nonsplit_in_commutator_tower_of_mod_twelve_ne_one L hζ (by decide) (by decide) (by decide)

open scoped Classical in
/-- A late complete-splitting cell has the same prime set after applying the congruence filter. -/
theorem split_cell_filter_mod_twelve_eq (F : Type*) [Field F] [NumberField F] [IsGalois ℚ F]
    {ζ : F} (hζ : IsPrimitiveRoot ζ 12) {m : ℕ} (hm : 6 ≤ m) :
    (((cellIndices m).filter Nat.Prime).filter (rationalPrimeSplitsCompletely F)).filter
      (fun p ↦ p % 12 = 1) = ((cellIndices m).filter Nat.Prime).filter (rationalPrimeSplitsCompletely F) := by
  apply Finset.filter_eq_self.mpr
  intro p hp
  rcases Finset.mem_filter.mp hp with ⟨hp, hs⟩
  rcases Finset.mem_filter.mp hp with ⟨hc, hprime⟩
  have hlow := (Finset.mem_filter.mp hc).2
  exact split_prime_mod_twelve_eq_one F hζ hprime (by omega) hs

open scoped Classical in
/-- The filter preserves both cell prime sets, hence their products and the lower-only factor. -/
theorem commutator_tower_split_cell_filters_mod_twelve_eq
    (L : Type u) [Field L] [NumberField L] [IsGalois ℚ L]
    {ζ : L} (hζ : IsPrimitiveRoot ζ 12) {m : ℕ} (hm : 6 ≤ m) :
    let B := IntermediateField.fixedField (commutator (L ≃ₐ[ℚ] L))
    let split (F : Type u) [Field F] [NumberField F] :=
      ((cellIndices m).filter Nat.Prime).filter (rationalPrimeSplitsCompletely F)
    ((split B).filter (fun p ↦ p % 12 = 1) = split B) ∧
      ((split L).filter (fun p ↦ p % 12 = 1) = split L) := by
  let B := IntermediateField.fixedField (commutator (L ≃ₐ[ℚ] L))
  let : IsGalois ℚ B := by dsimp [B]; infer_instance
  let z : B := ⟨ζ, primitive_twelfth_root_mem_commutator_fixed L hζ⟩
  have hz : IsPrimitiveRoot z 12 := IsPrimitiveRoot.of_map_of_injective (f := B.val) hζ B.val.injective
  exact ⟨split_cell_filter_mod_twelve_eq B hz hm, split_cell_filter_mod_twelve_eq L hζ hm⟩

end FieldTarget

#print axioms FieldTarget.primitive_twelfth_root_mem_commutator_fixed
#print axioms FieldTarget.split_prime_mod_twelve_eq_one
#print axioms FieldTarget.nonsplit_in_commutator_tower_of_mod_twelve_ne_one
#print axioms FieldTarget.primes_47_and_59_nonsplit_in_commutator_tower
#print axioms FieldTarget.split_cell_filter_mod_twelve_eq
#print axioms FieldTarget.commutator_tower_split_cell_filters_mod_twelve_eq
