import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.FrobRestrict
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Bridge
/- Modified locally for Nick's invariant-family experiment. Adapted from
   OpenAI math, Apache-2.0 (see UPSTREAM-LICENSE.txt), commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
   lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/High/
   Places.lean and Bridge.lean. Changes pool different Frobenius elements
   using closure of the installed family. -/

noncomputable section
namespace Orbit23
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes OAI.NumberTheory.Transcendence.Arith

variable {K : Type} [Field K] [NumberField K]

open scoped Classical in
private def places (B : Band) (g : Gal(K/ℚ)) (x : ℝ) : Finset (FinPlace K) :=
  (B.primes x).biUnion (frobPlaces g)

private lemma of_mem {B : Band} {g : Gal(K/ℚ)} {x : ℝ} {v : FinPlace K}
    (hv : v ∈ places B g x) : v.resPrime ∈ B.primes x ∧ IsFrob v g := by
  classical
  obtain ⟨p, hp, hv⟩ := Finset.mem_biUnion.mp hv
  obtain ⟨rfl, h⟩ := mem_frobPlaces.mp hv
  exact ⟨hp, h⟩

private lemma accounting (B : Band) (g : Gal(K/ℚ)) (x : ℝ)
    (tag : FinPlace K → ℕ) (n : ℕ) (h : ∀ v ∈ places B g x, tag v = n) :
    ∑ v ∈ places B g x, v.place.weight * (tag v * dLog v.resPrime)
      = n * B.weight x (primeWeight g) := by
  classical
  have dis : (B.primes x : Set Nat.Primes).PairwiseDisjoint (frobPlaces g) :=
    fun _ _ _ _ hne => Finset.disjoint_left.mpr fun _ hi hj =>
      hne ((mem_frobPlaces.mp hi).1.symm.trans (mem_frobPlaces.mp hj).1)
  rw [places, Finset.sum_biUnion dis, Band.weight, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [primeWeight, mass, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [(mem_frobPlaces.mp hv).1, h v (Finset.mem_biUnion.mpr ⟨p, hp, hv⟩)]
  ring


variable [IsGalois ℚ K]
def pooled (F : Finset Gal(K/ℚ)) (p : Nat.Primes) : ℝ :=
  ∑ t ∈ F, primeWeight t p

theorem select (core boost : Band) (hd : Disjoint core.carrier boost.carrier)
    (g : Gal(K/ℚ)) (F : Finset Gal(K/ℚ)) (m : ℕ) (x : ℝ) :
    ∃ (D : Finset (FinPlace K)) (tag : FinPlace K → ℕ),
      (∑ v ∈ D, v.place.weight * (tag v * dLog v.resPrime)) =
        m * core.weight x (primeWeight g) + boost.weight x (pooled F) ∧
      ∀ v ∈ D,
        (tag v = m ∧ v.resPrime ∈ core.primes x ∧ IsFrob v g) ∨
        (tag v = 1 ∧ v.resPrime ∈ boost.primes x ∧ ∃ t ∈ F, IsFrob v t) := by
  classical
  let Z := F.biUnion (fun t => places boost t x)
  have mem (v) (hv : v ∈ Z) : v.resPrime ∈ boost.primes x ∧ ∃ t ∈ F, IsFrob v t := by
    obtain ⟨t,ht,hv⟩ := Finset.mem_biUnion.mp hv
    exact ⟨(of_mem hv).1,t,ht,(of_mem hv).2⟩
  let tag (v : FinPlace K) := if v ∈ places core g x then m else 1
  have dis : Disjoint (places core g x) Z :=
    Finset.disjoint_left.mpr fun v hv hv' => Set.disjoint_left.mp hd
      (core.mem_primes.mp (of_mem hv).1) (boost.mem_primes.mp (mem v hv').1)
  have hm : ∀ v ∈ places core g x, tag v = m := fun v hv => ite_eq_left hv
  have h1 : ∀ v ∈ Z, tag v = 1 :=
    fun v hv => ite_eq_right (Finset.disjoint_left.mp dis.symm hv)
  refine ⟨places core g x ∪ Z, tag, ?_, ?_⟩
  · rw [Finset.sum_union dis, accounting _ _ _ _ _ hm]
    congr 1
    have sep : (F : Set Gal(K/ℚ)).PairwiseDisjoint (fun t => places boost t x) := by
      intro a _ b _ ne
      exact Finset.disjoint_left.mpr fun _ ha hb => ne ((of_mem ha).2.unique (of_mem hb).2)
    unfold Z
    rw [Finset.sum_biUnion sep,Band.weight]
    unfold pooled
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t ht => ?_
    have aux : ∀ v ∈ places boost t x, tag v = 1 :=
      fun v hv => h1 v (Finset.mem_biUnion.mpr ⟨t,ht,hv⟩)
    rw [accounting _ _ _ _ _ aux,Nat.cast_one,one_mul]
    rfl
  · intro v hv
    rcases Finset.mem_union.mp hv with hv | hv
    · exact Or.inl ⟨hm v hv, of_mem hv⟩
    · exact Or.inr ⟨h1 v hv, mem v hv⟩

#print axioms select
end Orbit23
