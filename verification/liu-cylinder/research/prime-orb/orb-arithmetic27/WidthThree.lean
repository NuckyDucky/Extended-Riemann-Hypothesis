import WidthStock
import WidthLocalLower

/-! ## A disjoint third source of Frobenius tags -/
noncomputable section
namespace OrbArithmetic.Width
open Filter Real Topology NumberField FieldTarget
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High
set_option linter.concreteInstances false
set_option maxRecDepth 5000
set_option maxHeartbeats 950000
open OrbArithmetic.Windows
open scoped Classical

/- Adapted from OpenAI math Activation/High/Places, 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0. -/
variable {K : Type} [Field K] [NumberField K] {B : Band}

def localPlaces (P : Finset Nat.Primes) (g : Gal(K/ℚ)) : Finset (FinPlace K) :=
  P.biUnion (frobPlaces g)

lemma at_local {P : Finset Nat.Primes} {g : Gal(K/ℚ)} {v : FinPlace K}
    (hv : v ∈ localPlaces P g) : v.resPrime ∈ P ∧ IsFrob v g := by
  obtain ⟨p, hp, hv⟩ := Finset.mem_biUnion.mp hv
  obtain ⟨rfl, h⟩ := mem_frobPlaces.mp hv
  exact ⟨hp,h⟩

lemma local_price (P : Finset Nat.Primes) (g : Gal(K/ℚ))
    (tag : FinPlace K → ℕ) (h : ∀ v ∈ localPlaces P g, tag v = 1) :
    ∑ v ∈ localPlaces P g, v.place.weight * (tag v * dLog v.resPrime)
      = ∑ p ∈ P, primeWeight g p := by
  have dis : (P : Set Nat.Primes).PairwiseDisjoint (frobPlaces g) :=
    fun _ _ _ _ hne => Finset.disjoint_left.mpr fun _ hi hj =>
      hne ((mem_frobPlaces.mp hi).1.symm.trans (mem_frobPlaces.mp hj).1)
  rw [localPlaces,Finset.sum_biUnion dis]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [primeWeight,mass,Finset.sum_mul]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [(mem_frobPlaces.mp hv).1,h v (Finset.mem_biUnion.mpr ⟨p,hp,hv⟩)]
  simp

lemma three_places {core : Band} (dis : Disjoint core.carrier B.carrier)
    (g : Gal(K/ℚ)) (m : ℕ) {x b : ℝ}
    (high : ∀ y ∈ core.carrier ∪ B.carrier, b < y)
    (P : Finset Nat.Primes) (low : ∀ p ∈ P, x * p.val ≤ b) :
    ∃ (D : Finset (FinPlace K)) (tag : FinPlace K → ℕ),
      (∑ v ∈ D, v.place.weight * (tag v * dLog v.resPrime)) =
        m * core.weight x (primeWeight g) + B.weight x (primeWeight (1 : Gal(K/ℚ))) +
          ∑ p ∈ P, primeWeight (1 : Gal(K/ℚ)) p ∧
      ∀ v ∈ D,
        (tag v = m ∧ v.resPrime ∈ core.primes x ∧ IsFrob v g) ∨
        (tag v = 1 ∧ v.resPrime ∈ B.primes x ∧ IsFrob v 1) ∨
        (tag v = 1 ∧ v.resPrime ∈ P ∧ IsFrob v 1) := by
  obtain ⟨D,tag,price,src⟩ := select_places core B dis g m x
  let J := localPlaces P (1 : Gal(K/ℚ))
  have dj : Disjoint D J := by
    refine Finset.disjoint_left.mpr fun v hv hw => ?_
    refine (high _ ?_).not_ge (low _ (at_local hw).1)
    rcases src v hv with h|h
    · exact Or.inl (core.mem_primes.mp h.2.1)
    · exact Or.inr (B.mem_primes.mp h.2.1)
  let give (v : FinPlace K) := if v ∈ D then tag v else 1
  have old : ∀ v ∈ D, give v = tag v := fun _ h => ite_eq_left h
  have more : ∀ v ∈ J, give v = 1 := fun _ h => ite_eq_right (Finset.disjoint_left.mp dj.symm h)
  refine ⟨D ∪ J,give,?_,?_⟩
  · rw [Finset.sum_union dj,local_price P 1 give more,← price]
    exact congrArg (· + _) (Finset.sum_congr rfl (fun v hv => by rw [old v hv]))
  · intro v hv
    rcases Finset.mem_union.mp hv with h|h
    · rw [old v h]
      exact (src v h).imp_right Or.inl
    · exact .inr (.inr ⟨more v h,at_local h⟩)

#print axioms local_price
#print axioms three_places
end OrbArithmetic.Width
