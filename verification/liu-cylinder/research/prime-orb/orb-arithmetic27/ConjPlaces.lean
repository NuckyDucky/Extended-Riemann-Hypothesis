import LayerGain
import FrobeniusConjugacy

/-! ## Collect tag one at every available Frobenius direction -/
noncomputable section
namespace OrbArithmetic.Directions
open Filter Real NumberField FieldTarget
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High Activation.Extraction Activation.LowSensors
open OrbArithmetic.Windows
open scoped Topology Classical
set_option linter.concreteInstances false
set_option maxRecDepth 6000
set_option maxHeartbeats 950000
open MeasureTheory
open OrbArithmetic.Points OrbArithmetic.Layers
open OAI.NumberTheory.Transcendence.Arith

/- Extends OpenAI math Activation/High/Places,
revision 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0. -/
open private places of_mem accounting from
  OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Places

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]

theorem select (core boost : Band) (hd : Disjoint core.carrier boost.carrier)
    (g : Gal(K/ℚ)) (Ω : Finset (Gal(K/ℚ))) (m : ℕ) (x : ℝ) :
    ∃ (D : Finset (FinPlace K)) (tag : FinPlace K → ℕ),
      (∑ v ∈ D, v.place.weight * (tag v * dLog v.resPrime)) =
        m * core.weight x (primeWeight g) + ∑ a ∈ Ω, boost.weight x (primeWeight a) ∧
      ∀ v ∈ D,
        (tag v = m ∧ v.resPrime ∈ core.primes x ∧ IsFrob v g) ∨
        (tag v = 1 ∧ v.resPrime ∈ boost.primes x ∧ ∃ a ∈ Ω, IsFrob v a) := by
  let A := places core g x
  let P (a : Gal(K/ℚ)) := places boost a x
  let B := Ω.biUnion P
  let tag (v : FinPlace K) := if v ∈ A then m else 1
  have dis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro v hv hv'
    obtain ⟨a,_,ha⟩ := Finset.mem_biUnion.mp hv'
    exact Set.disjoint_left.mp hd (core.mem_primes.mp (of_mem hv).1)
      (boost.mem_primes.mp (of_mem (g := a) ha).1)
  have pair : (↑Ω : Set (Gal(K/ℚ))).PairwiseDisjoint P := by
    intro a _ b _ h
    exact Finset.disjoint_left.mpr fun v hv hv' =>
      h ((of_mem hv).2.unique (of_mem hv').2)
  have hm (v : FinPlace K) (hv : v ∈ A) : tag v = m := ite_eq_left hv
  have h1 (v : FinPlace K) (hv : v ∈ B) : tag v = 1 := ite_eq_right (Finset.disjoint_left.mp dis.symm hv)
  refine ⟨A ∪ B,tag,?_,?_⟩
  · rw [Finset.sum_union dis,accounting _ _ _ _ _ hm]
    congr 1
    unfold B
    rw [Finset.sum_biUnion pair]
    refine Finset.sum_congr rfl (fun a ha => ?_)
    exact (accounting boost a x tag 1 (fun v hv => h1 v
      (Finset.mem_biUnion.mpr ⟨a,ha,hv⟩))).trans (by rw [Nat.cast_one,one_mul])
  · intro v hv
    rcases Finset.mem_union.mp hv with h|h
    · exact .inl ⟨hm v h, of_mem h⟩
    · obtain ⟨a,ha,vh⟩ := Finset.mem_biUnion.mp h
      exact .inr ⟨h1 v h,(of_mem vh).1,a,ha,(of_mem vh).2⟩

#print axioms select
end OrbArithmetic.Directions
