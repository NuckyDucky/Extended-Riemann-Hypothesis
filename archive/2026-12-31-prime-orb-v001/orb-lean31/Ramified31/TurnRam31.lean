import TurnMean
import Discriminant23RamifiedPrime

noncomputable section
namespace PrimeOrb.Ramified31
open FieldTarget NumberField OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open scoped NumberField Classical
local notation "W" => Discriminant23GaloisField
local notation "F23" => (discriminant23QuadraticSubfield : Type)
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000

/-- A square principal ideal forces even absolute ramification indices. -/
theorem even_idx {K : Type} [Field K] [NumberField K] (v : FinPlace K)
    (x : 𝓞 K) (hx : x^2 = -(v.resPrime.val : 𝓞 K)) : 2 ∣ v.e := by
  have he : v.e = multiplicity v.asIdeal (Ideal.span {(v.resPrime.val : 𝓞 K)}) := by
    rw [FinPlace.e, Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity (v.asIdeal.under ℤ),
      v.under_int, Ideal.map_span, Set.image_singleton, map_natCast]
    apply Ideal.map_ne_bot_of_ne_bot
    rw [v.under_int]
    simpa using v.resPrime.property.ne_zero
  have hi : Ideal.span {(v.resPrime.val : 𝓞 K)} = Ideal.span {x} ^ 2 := by
    rw [Ideal.span_singleton_pow,hx,Ideal.span_singleton_neg]
  rw [he,hi,multiplicity_pow (Ideal.prime_of_isPrime v.ne_bot v.isPrime)]
  exact dvd_mul_right _ _

theorem even_23 (v : FinPlace W) (h : v.resPrime.val = 23) : 2 ∣ v.e := by
  apply even_idx v (algebraMap (𝓞 F23) (𝓞 W) discriminant23RamifiedGenerator)
  rw [← map_pow,discriminant23_ramifiedGenerator_sq,map_neg,map_ofNat,h,Nat.cast_ofNat]

theorem empty_23 (g : Gal(W/ℚ)) (p : Nat.Primes) (hp : p.val = 23) :
    frobPlaces g p = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro v hv
  obtain ⟨hv,hg⟩ := mem_frobPlaces.mp hv
  have h := even_23 v (by rw [hv,hp])
  rw [hg.1] at h
  exact (by decide : ¬ (2:ℕ) ∣ 1) h

theorem weight_23 (g : Gal(W/ℚ)) (p : Nat.Primes) (hp : p.val = 23) :
    primeWeight g p = 0 := by
  rw [primeWeight,mass,empty_23 g p hp,Finset.sum_empty,zero_mul]

theorem turn_23 (p : Nat.Primes) (hp : p.val = 23) : TurnMean.turn p = 0 := by
  obtain ⟨x,hx⟩ := Paper.one_turn
  rw [TurnMean.turn,hx,weight_23 _ p hp,mul_zero]

#print axioms even_idx
#print axioms even_23
#print axioms empty_23
#print axioms weight_23
#print axioms turn_23
end PrimeOrb.Ramified31
end

