import ResidualPlan

/-! ## The exact minimum number of distinct retained messages

Uses the OpenAI math plane and price API, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
noncomputable section
namespace OrbArithmetic.Residual
open Filter Real NumberField FieldTarget MeasureTheory
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.Extraction
open OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror (reflY reflY_zero reflY_one reflY_symm reflY_reflY reflY_eq)
open scoped Classical RealInnerProductSpace Topology
set_option linter.concreteInstances false
set_option maxRecDepth 5000
set_option maxHeartbeats 950000

variable {K : Type} [Field K] [NumberField K] {Q : DigitPrime K} {sa : ScaleParams}
  {s : Scale Q.q sa} {E ι X : Type} {n C : ℕ} {V : View Plane E}
  {a : ι → Low Q E} {y : Fin n → E → 𝓞 K}

variable {F κ : Type} {W : View Plane F} {b : κ → Low Q F} {z : Fin n → F → 𝓞 K}

open OrbArithmetic.Channel
variable {T Y : Type} {G : ColdPrice K} {J : ColdPrice (ZMod Q.q)}

variable {S I : Type} {M j k : ℕ} {u : S → I} {f : S → T}

variable {g : E → Y} {z : E → S}

def mark (g : E → Y) (u : S → I) (z : E → S) (b : Set.range g) : I :=
  u (z b.property.choose)

theorem Plan.entry (h : Plan z g u f M) (e : E) :
    mark g u z ⟨g e,e,rfl⟩ = u (z e) :=
  h.kept _ e (Classical.choose_spec (show g e ∈ Set.range g from ⟨e,rfl⟩))

variable [Fintype S] [Nonempty S] [Finite E]

theorem Plan.fibre (h : Plan z g u f M) (hz : Function.Surjective z) (hm : 0 < M)
    (i : I) : slotsFor u f M i ≤ Nat.card {b : Set.range g // mark g u z b = i} := by
  apply (units_iff hm).mpr
  obtain ⟨t,ht⟩ := top_cell u f i
  rw [ht,← Nat.card_fin M,← Nat.card_prod]
  choose v hv using hz
  have a (x : cell u f i t) : mark g u z ⟨g (v x),v x,rfl⟩ = i := by
    rw [h.entry,hv]
    exact x.property.1
  refine Nat.card_le_card_of_injective
    (fun x => (⟨⟨g (v x),v x,rfl⟩,a x⟩,h.send (v x))) ?_
  intro x y he
  have same : g (v x) = g (v y) := congrArg Subtype.val (congrArg Subtype.val (congrArg Prod.fst he))
  have eq : f (z (v x)) = f (z (v y)) := by
    rw [hv,hv]
    exact x.property.2.trans y.property.2.symm
  exact Subtype.ext ((hv x).symm.trans ((h.finish _ _ same eq (congrArg Prod.snd he)).trans (hv y)))

theorem Plan.minimal [Fintype I] (h : Plan z g u f M) (hz : Function.Surjective z)
    (hm : 0 < M) : width u f M ≤ Nat.card (Set.range g) := by
  let := Fintype.ofFinite (Set.range g)
  have e := Fintype.card_congr (Equiv.sigmaFiberEquiv (mark g u z))
  rw [Fintype.card_sigma] at e
  rw [Nat.card_eq_fintype_card,← e]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Nat.card_eq_fintype_card]
  exact h.fibre hz hm i

#print axioms Plan.entry
#print axioms Plan.fibre
#print axioms Plan.minimal
end OrbArithmetic.Residual
