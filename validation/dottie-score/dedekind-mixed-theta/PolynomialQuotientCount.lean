import Mathlib.Data.ZMod.QuotientRing
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.RingTheory.Polynomial.Basic

/-! Quotient counts over a product of distinct primes and over a residue
field. These lemmas retain the actual integer reduction maps. -/

namespace FieldTarget

open Finset Polynomial

noncomputable section

/-- Reducing a polynomial quotient by a prime amounts to reducing its
generating ideal coefficient by coefficient. -/
def polynomialQuotientReduction (J : Ideal ℤ[X]) (p : ℕ) :
    ((ℤ[X] ⧸ J) ⧸ Ideal.span ({(p : ℤ[X] ⧸ J)} : Set (ℤ[X] ⧸ J))) ≃+*
      (ZMod p)[X] ⧸ J.map (Polynomial.mapRingHom (Int.castRingHom (ZMod p))) := by
  let z := Int.castRingHom (ZMod p)
  let q := Polynomial.mapRingHom z
  let I := Ideal.span ({C (p : ℤ)} : Set ℤ[X])
  let Q := Ideal.Quotient.mk (J.map q)
  have hq : Function.Surjective q :=
    Polynomial.map_surjective z (ZMod.ringHom_surjective z)
  have hki : RingHom.ker q = I := by
    simp only [q, z, I, Polynomial.ker_mapRingHom, ZMod.ker_intCastRingHom,
      Ideal.map_span, Set.image_singleton]
  have hK : RingHom.ker (Q.comp q) = J ⊔ I := by
    dsimp only [Q]
    rw [← RingHom.comap_ker, Ideal.mk_ker, Ideal.comap_map_of_surjective _ hq]
    change J ⊔ RingHom.ker q = J ⊔ I
    rw [hki]
  have hSpan : I.map (Ideal.Quotient.mk J) =
      Ideal.span ({(p : ℤ[X] ⧸ J)} : Set (ℤ[X] ⧸ J)) := by
    simp only [I, Ideal.map_span, Set.image_singleton]
    have hp : (C (p : ℤ) : ℤ[X]) = (p : ℤ[X]) :=
      map_natCast (C : ℤ →+* ℤ[X]) p
    rw [hp, map_natCast]
  exact (Ideal.quotEquivOfEq hSpan.symm).trans
    ((DoubleQuot.quotQuotEquivQuotSup J I).trans
      ((Ideal.quotEquivOfEq hK.symm).trans
        (RingHom.quotientKerEquivOfSurjective (Ideal.Quotient.mk_surjective.comp hq))))

/-- Integer factors with pairwise coprime moduli give a product of quotient
cardinalities. Prime powers may be used directly as the factors. -/
theorem card_quotient_coprime_product (R : Type*) [CommRing R] {ι : Type*}
    (s : Finset ι) (q : ι → ℕ) (hC : Pairwise (fun a b : ↥s ↦ (q a.val).Coprime (q b.val))) :
    Nat.card (R ⧸ Ideal.span ({((∏ p ∈ s, q p : ℕ) : R)} : Set R)) =
      ∏ p ∈ s, Nat.card (R ⧸ Ideal.span ({(q p : R)} : Set R)) := by
  let I (p : ↥s) := Ideal.span ({(q p.val : R)} : Set R)
  have hI : Pairwise (fun a b : ↥s ↦ IsCoprime (I a) (I b)) := by
    intro a b hab
    apply Ideal.isCoprime_iff_sup_eq.mpr
    exact (Ideal.sup_eq_top_iff_isCoprime _ _).mpr (hC hab).cast
  have hInf : (⨅ p : ↥s, I p) = Ideal.span ({((∏ p ∈ s, q p : ℕ) : R)} : Set R) := by
    rw [← Finset.prod_coe_sort s q]
    exact Ideal.iInf_span_singleton_natCast hC
  rw [← hInf, Nat.card_congr (Ideal.quotientInfRingEquivPiQuotient I hI).toEquiv, Nat.card_pi]
  exact Finset.prod_coe_sort s
    (fun p : ι ↦ Nat.card (R ⧸ Ideal.span ({(q p : R)} : Set R)))

/-- The cardinality of a quotient by distinct rational primes is the
product of the cardinalities of its prime reductions. -/
theorem card_quotient_prime_product (R : Type*) [CommRing R] (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime) :
    Nat.card (R ⧸ Ideal.span ({((∏ p ∈ s, p : ℕ) : R)} : Set R)) =
      ∏ p ∈ s, Nat.card (R ⧸ Ideal.span ({(p : R)} : Set R)) := by
  apply card_quotient_coprime_product R s id
  intro a b hab
  exact (Nat.coprime_primes (hs a.val a.property) (hs b.val b.property)).mpr
    (fun he ↦ hab (Subtype.ext he))

/-- Three polynomial conditions over a field give a quotient whose
dimension is the degree of their common gcd. -/
theorem card_poly_quotient_span_three {F : Type*} [Field F] [DecidableEq F]
    {f g h : F[X]} (hf : f ≠ 0) :
    Nat.card (F[X] ⧸ Ideal.span ({h, f, g} : Set F[X])) =
      (Nat.card F) ^ (gcd h (gcd f g)).natDegree := by
  have hn : gcd h (gcd f g) ≠ 0 := gcd_ne_zero_of_right (gcd_ne_zero_of_left hf)
  rw [Ideal.span_insert h ({f, g} : Set F[X]), ← _root_.span_gcd f g,
    ← Ideal.span_insert h ({gcd f g} : Set F[X]), ← _root_.span_gcd h (gcd f g)]
  change Nat.card (AdjoinRoot (gcd h (gcd f g))) = _
  simpa only [Nat.card_fun, Nat.card_fin, AdjoinRoot.powerBasis_dim] using
    Nat.card_congr (AdjoinRoot.powerBasis hn).basis.equivFun.toEquiv

#print axioms polynomialQuotientReduction
#print axioms card_quotient_prime_product
#print axioms card_poly_quotient_span_three

end
end FieldTarget
