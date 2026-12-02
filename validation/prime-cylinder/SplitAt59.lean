import NonCMFieldDescent
import PrimeCylinderAudit

namespace FieldTarget

open NumberField
open scoped NumberField

/-- The three slots of the archived cubic at 59, calculated in the residue field. -/
theorem cubic_roots_at_59 :
    ∀ x : ZMod 59, x ^ 3 - x - 1 = 0 ↔ x = 4 ∨ x = 13 ∨ x = 42 := by decide +kernel

/-- An integral square root of minus one excludes a residue homomorphism to F₅₉. -/
theorem no_reduction_at_59_of_primitive_twelfth_root (L : Type*) [Field L] [NumberField L]
    {ζ : L} (hζ : IsPrimitiveRoot ζ 12) (φ : 𝓞 L →+* ZMod 59) : False := by
  have hsq : (ζ ^ 6) ^ 2 = 1 := by rw [← pow_mul]; exact hζ.pow_eq_one
  have hneg : ζ ^ 6 = -1 := (sq_eq_one_iff.mp hsq).resolve_left
    (hζ.pow_ne_one_of_pos_of_lt (by decide) (by decide))
  let z : 𝓞 L := ⟨ζ, hζ.isIntegral (by decide)⟩
  have hi : (z ^ 3) ^ 2 = -1 := by
    apply Subtype.ext
    change (ζ ^ 3) ^ 2 = -1
    rw [← pow_mul]; exact hneg
  have hp := congrArg φ hi
  simp only [map_pow, map_neg, map_one] at hp
  exact (by decide +kernel : ∀ x : ZMod 59, x ^ 2 ≠ -1) (φ z ^ 3) hp

/-- Complete splitting at 59 would supply precisely such a residue homomorphism. -/
theorem prime_59_not_split_in_twelfth_root_overfield (L : Type*) [Field L] [NumberField L]
    [IsGalois ℚ L] {ζ : L} (hζ : IsPrimitiveRoot ζ 12) :
    ¬ rationalPrimeSplitsCompletely L 59 := by
  classical
  let : Fact (Nat.Prime 59) := ⟨by decide⟩
  let I := Ideal.span ({((59 : ℕ) : ℤ)} : Set ℤ)
  let : I.IsMaximal := Int.ideal_span_isMaximal_of_prime 59
  let : I.IsPrime := Ideal.IsMaximal.isPrime inferInstance
  let : MulSemiringAction Gal(L/ℚ) (𝓞 L) := IsIntegralClosure.MulSemiringAction ℤ ℚ L (𝓞 L)
  let : IsGaloisGroup Gal(L/ℚ) ℤ (𝓞 L) := IsGaloisGroup.of_isFractionRing Gal(L/ℚ) ℤ (𝓞 L) ℚ L
  have hI : I ≠ ⊥ := by simp [I]
  obtain ⟨Q⟩ := Ideal.nonempty_primesOver (R := ℤ) (S := 𝓞 L) I
  let : Q.val.IsPrime := Q.property.1
  let : Q.val.LiesOver I := Q.property.2
  let : Q.val.IsMaximal := Q.property.1.isMaximal (Ideal.ne_bot_of_liesOver_of_ne_bot hI Q.val)
  intro hs
  change (I.primesOver (𝓞 L)).ncard = Module.finrank ℚ L at hs
  have h := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn I (𝓞 L) Gal(L/ℚ)
  rw [hs, IsGalois.card_aut_eq_finrank] at h
  have hef : I.ramificationIdxIn (𝓞 L) * I.inertiaDegIn (𝓞 L) = 1 :=
    Nat.eq_of_mul_eq_mul_left Module.finrank_pos (h.trans (Nat.mul_one _).symm)
  have hf : I.inertiaDegIn (𝓞 L) = 1 :=
    Nat.eq_one_of_dvd_one ⟨I.ramificationIdxIn (𝓞 L), hef.symm.trans (Nat.mul_comm _ _)⟩
  rw [Ideal.inertiaDegIn_eq_inertiaDeg I Q.val Gal(L/ℚ), Ideal.inertiaDeg_eq_of_isMaximal I Q.val] at hf
  let A := ℤ ⧸ I
  let B := (𝓞 L) ⧸ Q.val
  let : Field A := Ideal.Quotient.field I
  let : Field B := Ideal.Quotient.field Q.val
  let e : A ≃+* B := RingEquiv.ofBijective (algebraMap A B) (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hf)
  exact no_reduction_at_59_of_primitive_twelfth_root L hζ
    (((Int.quotientSpanNatEquivZMod 59).toRingHom.comp e.symm.toRingHom).comp (Ideal.Quotient.mk Q.val))

/-- The same rational prime changes its complete-splitting classification in the reduction. -/
theorem prime_59_changes_at_enlargement (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]
    {ζ : L} (hζ : IsPrimitiveRoot ζ 12) :
    rationalPrimeSplitsCompletely Discriminant23GaloisField 59 ∧ ¬ rationalPrimeSplitsCompletely L 59 :=
  ⟨((PrimeHorn.CylinderAudit.displayed_three_iff_eligible_green (p := 59) (by decide)).mp
    (by decide +kernel)).2, prime_59_not_split_in_twelfth_root_overfield L hζ⟩

#print axioms cubic_roots_at_59
#print axioms no_reduction_at_59_of_primitive_twelfth_root
#print axioms prime_59_not_split_in_twelfth_root_overfield
#print axioms prime_59_changes_at_enlargement

end FieldTarget
