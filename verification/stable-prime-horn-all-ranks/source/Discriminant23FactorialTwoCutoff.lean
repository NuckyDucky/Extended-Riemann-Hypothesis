import Discriminant23FactorialSplitMask
import DedekindGaloisSplitCells

namespace SuperZetaResearch.Discriminant23SplitMass

open ArtinPrimitiveRootsConjecture FieldTarget Finset NumberField Set
open scoped NumberField Classical
open private galois_unramified_prime_count from DedekindGaloisSplitCells

noncomputable section

local notation "F23" => (discriminant23QuadraticSubfield : Type)
local notation "L23" => Discriminant23GaloisField

/-- The rational prime has the same inertia degree using integer or
rational ring-of-integers coordinates. -/
private theorem inertiaDegIn_rat_eq (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K]
    {p : ℕ} (hp : p.Prime) :
    (Ideal.span {(p : 𝓞 ℚ)}).inertiaDegIn (𝓞 K) =
      (Ideal.span {(p : ℤ)}).inertiaDegIn (𝓞 K) := by
  let I : Ideal ℤ := Ideal.span {(p : ℤ)}
  let J : Ideal (𝓞 ℚ) := Ideal.span {(p : 𝓞 ℚ)}
  let f : ℤ →+* 𝓞 ℚ := algebraMap ℤ (𝓞 ℚ)
  let : Fact p.Prime := ⟨hp⟩
  let : I.IsMaximal := Int.ideal_span_isMaximal_of_prime p
  let : J.IsMaximal := (cutoffRationalPrime hp).isMaximal
  let : J.IsPrime := Ideal.IsMaximal.isPrime inferInstance
  have hf : f = Rat.ringOfIntegersEquiv.symm.toRingHom := Subsingleton.elim _ _
  have hSurj : Function.Surjective f := hf.symm ▸ Rat.ringOfIntegersEquiv.symm.surjective
  have hInj : Function.Injective f := hf.symm ▸ Rat.ringOfIntegersEquiv.symm.injective
  have hMap : I.map f = J := by simp [I, J, Ideal.map_span]
  let : J.LiesOver I := ⟨by
    change I = Ideal.comap f J
    rw [← hMap, Ideal.comap_map_of_bijective f ⟨hInj, hSurj⟩]⟩
  obtain ⟨P⟩ := Ideal.nonempty_primesOver (R := 𝓞 ℚ) (S := 𝓞 K) J
  let : P.val.IsPrime := P.property.1
  let : P.val.LiesOver J := P.property.2
  let : P.val.LiesOver I := Ideal.LiesOver.trans P.val J I
  let : MulSemiringAction Gal(K/ℚ) (𝓞 K) := IsIntegralClosure.MulSemiringAction ℤ ℚ K (𝓞 K)
  let : IsGaloisGroup Gal(K/ℚ) (𝓞 ℚ) (𝓞 K) :=
    IsGaloisGroup.of_isFractionRing Gal(K/ℚ) (𝓞 ℚ) (𝓞 K) ℚ K
  let : IsGaloisGroup Gal(K/ℚ) ℤ (𝓞 K) := IsGaloisGroup.of_isFractionRing Gal(K/ℚ) ℤ (𝓞 K) ℚ K
  have hN := Ideal.absNorm_pow_inertiaDeg J P.val
  change (Ideal.span {(p : 𝓞 ℚ)}).absNorm ^ _ = _ at hN
  rw [cutoffRationalSpan_absNorm] at hN
  have hDeg := Nat.pow_right_injective hp.two_le (hN.trans (Ideal.pow_inertiaDeg p P.val).symm)
  change J.inertiaDegIn (𝓞 K) = I.inertiaDegIn (𝓞 K)
  rw [Ideal.inertiaDegIn_eq_inertiaDeg J P.val Gal(K/ℚ),
    Ideal.inertiaDegIn_eq_inertiaDeg I P.val Gal(K/ℚ), hDeg]

private theorem sexticSplit_iff_inertiaDegIn {p : ℕ} (hp : p.Prime)
    (hdisc : ¬ (p : ℤ) ∣ discr L23) :
    rationalPrimeSplitsCompletely L23 p ↔
      (Ideal.span {(p : 𝓞 ℚ)}).inertiaDegIn (𝓞 L23) = 1 := by
  let I : Ideal ℤ := Ideal.span {(p : ℤ)}
  rw [inertiaDegIn_rat_eq L23 hp]
  change (I.primesOver (𝓞 L23)).ncard = Module.finrank ℚ L23 ↔ I.inertiaDegIn (𝓞 L23) = 1
  have hCount : (I.primesOver (𝓞 L23)).ncard * I.inertiaDegIn (𝓞 L23) = Module.finrank ℚ L23 :=
    galois_unramified_prime_count L23 hp hdisc
  constructor
  · intro h
    apply Nat.eq_of_mul_eq_mul_left (show 0 < Module.finrank ℚ L23 from Module.finrank_pos)
    simpa only [h, mul_one] using hCount
  · intro h
    simpa only [h, mul_one] using hCount

#print axioms inertiaDegIn_rat_eq
#print axioms sexticSplit_iff_inertiaDegIn

end
end SuperZetaResearch.Discriminant23SplitMass
