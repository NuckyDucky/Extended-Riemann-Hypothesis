import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.FrobRestrict
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Excess
import OAI.NumberTheory.Transcendence.Arith.Place.RelativeLemmas

/-!
# Frobenius transport between isomorphic number fields

Transport the place condition through the integer ring, then use the
normalized place-weight pushforward. This also applies at ramified primes.
-/

namespace FieldTarget.PrimePairs.FrobeniusConjugacy

open NumberField OAI.NumberTheory.Transcendence
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open scoped Classical

local notation "frobMass" => OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.mass

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

/-- Transport each arithmetic Frobenius congruence and the ramification condition. -/
theorem isFrob_comap (e : K ≃ₐ[ℚ] L) (g : Gal(K/ℚ)) (v : Arith.FinPlace L) :
    IsFrob (v.comap e.toRingHom) g ↔ IsFrob v ((e.symm.trans g).trans e) := by
  have he : v.e = (v.comap e.toRingHom).e := by
    rw [Arith.FinPlace.e_eq (i := e.toRingHom) (w := v) rfl]
    exact (congrArg _ (Arith.FinPlace.relE_equiv e.toRingEquiv v)).trans (mul_one _)
  let f := RingOfIntegers.mapRingHom e.toRingHom
  have hsur : Function.Surjective f := by
    intro y
    exact ⟨RingOfIntegers.mapRingHom e.symm.toRingHom y, Subtype.ext (e.apply_symm_apply _)⟩
  have hact (x : 𝓞 K) : f (g • x) = ((e.symm.trans g).trans e) • f x := by
    apply Subtype.ext
    change e (g (x : K)) = e (g (e.symm (e (x : K))))
    rw [e.symm_apply_apply]
  rw [IsFrob, IsFrob, ← he, Arith.FinPlace.resPrime_comap]
  refine and_congr_right fun _ => ?_
  rw [hsur.forall]
  refine forall_congr' fun x => ?_
  change f (g • x - x ^ v.resPrime.val) ∈ v.asIdeal ↔ _
  rw [map_sub, map_pow, hact]

theorem mass_equiv (e : K ≃ₐ[ℚ] L) (g : Gal(K/ℚ)) (p : Nat.Primes) :
    frobMass ((e.symm.trans g).trans e) p = frobMass g p := by
  have h := weight_push e.toRingHom p (fun v => if IsFrob v g then 1 else 0)
  apply Complex.ofReal_injective
  simpa only [OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.mass, frobPlaces, Finset.sum_filter, Complex.ofReal_sum,
    apply_ite Complex.ofReal, Complex.ofReal_zero, isFrob_comap, mul_ite, mul_one, mul_zero] using h

theorem primeWeight_equiv (e : K ≃ₐ[ℚ] L) (g : Gal(K/ℚ)) :
    primeWeight ((e.symm.trans g).trans e) = primeWeight g := by
  funext p
  rw [primeWeight, primeWeight, mass_equiv]

theorem mass_conj (u g : Gal(K/ℚ)) (p : Nat.Primes) :
    frobMass (u * g * u⁻¹) p = frobMass g p := mass_equiv u g p

theorem primeWeight_conj (u g : Gal(K/ℚ)) :
    primeWeight (u * g * u⁻¹) = primeWeight g := primeWeight_equiv u g

theorem excess_conj {K : Type} [Field K] [NumberField K] {q : ℕ} {P : ScaleParams} (s : Scale q P) (u g : Gal(K/ℚ)) :
    s.Excess (u * g * u⁻¹) ↔ s.Excess g := by
  rw [Scale.Excess, Scale.Excess, mul_inv_rev, mul_inv_rev, inv_inv, ← mul_assoc,
    primeWeight_conj]

theorem frobAnalytic_of_equiv (e : K ≃ₐ[ℚ] L) (h : FrobAnalytic K) : FrobAnalytic L := by
  intro g
  have hg := h ((e.symm.symm.trans g).trans e.symm)
  rw [primeWeight_equiv e.symm g, e.toLinearEquiv.finrank_eq] at hg
  exact hg

theorem frobAnalytic_equiv (e : K ≃ₐ[ℚ] L) : FrobAnalytic K ↔ FrobAnalytic L :=
  ⟨frobAnalytic_of_equiv e, frobAnalytic_of_equiv e.symm⟩

end FieldTarget.PrimePairs.FrobeniusConjugacy

#print axioms FieldTarget.PrimePairs.FrobeniusConjugacy.isFrob_comap
#print axioms FieldTarget.PrimePairs.FrobeniusConjugacy.mass_equiv
#print axioms FieldTarget.PrimePairs.FrobeniusConjugacy.primeWeight_equiv
#print axioms FieldTarget.PrimePairs.FrobeniusConjugacy.mass_conj
#print axioms FieldTarget.PrimePairs.FrobeniusConjugacy.primeWeight_conj
#print axioms FieldTarget.PrimePairs.FrobeniusConjugacy.excess_conj
#print axioms FieldTarget.PrimePairs.FrobeniusConjugacy.frobAnalytic_of_equiv
#print axioms FieldTarget.PrimePairs.FrobeniusConjugacy.frobAnalytic_equiv
