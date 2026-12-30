import EnvelopeValues

/-! ## Charging the joint range at common destinations

Uses the OpenAI math plane and price API, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
noncomputable section
namespace OrbArithmetic.Envelope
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

variable {Γ : Type} [Fintype ι] [Fintype Γ] {x : ℝ}

structure Grouping (a : ι → Low Q E) (Γ : Type) where
  which : ι → Γ
  cell : Γ → Cell
  dst : Γ → Plane
  source (j) : (a j).cell = cell (which j)
  target (j) : (a j).dest = dst (which j)

namespace Grouping
variable (g : Grouping a Γ)

abbrev Part (u : Γ) := {j : ι // g.which j = u}
def tuple (u : Γ) (e : E) (j : g.Part u) := (a j.val).x e
def count (u : Γ) := Nat.card (Set.range (g.tuple u))
def width (u : Γ) := (g.cell u ⊔ Cell.seg (g.dst u)).width - (g.cell u).width
def allowance (u : Γ) := g.width u * (log (g.count u) - Fintype.card (g.Part u) * log Q.q)

lemma charge_sum :
    charge a = ∑ u, g.width u * (Fintype.card (g.Part u) * log Q.q) := by
  rw [charge,← Fintype.sum_fiberwise g.which (fun j => (a j).charge)]
  refine Finset.sum_congr rfl fun u _ => ?_
  have e (j : g.Part u) : (a j.val).charge = g.width u * log Q.q := by
    rw [Low.charge_eq,g.source,g.target,j.property,width,mul_comm]
  simp only [e,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  ring

lemma full_sum [Finite E] [Nonempty E] (G : ColdPrice K)
    (hold : ∀ j, V.center.HoldsOn (a j).cell (a j).x)
    {α ℓ : ℝ} (hs : ∀ j, site α ℓ (a j) = (a j).dest) :
    G.center (expand V a α ℓ) ≤ G.center V + ∑ u, g.width u * log (g.count u) := by
  have held (u) : V.center.HoldsOn (g.cell u) (g.tuple u) := by
    apply View.HoldsOn.pi
    intro j
    have h := hold j.val
    rwa [g.source,j.property] at h
  let c : ∀ u, E → Set.range (g.tuple u) := fun u => Set.rangeFactorization (g.tuple u)
  have h := G.center_reveal_many V c g.cell (fun u => {g.dst u})
    (fun j => (held j).of_fiber fun _ _ e => Subtype.ext e)
  simp only [View.copies_singleton,Cell.hull_singleton] at h
  refine (G.center_mono ?_).trans h
  intro t e z ht
  refine ⟨ht.1,fun j hj => ?_⟩
  have he : c (g.which j) e = c (g.which j) z :=
    ht.2 _ (hj.trans ((hs j).trans (g.target j)))
  exact congrFun (congrArg Subtype.val he) ⟨j,rfl⟩
end Grouping

#print axioms Grouping.charge_sum
#print axioms Grouping.full_sum
end OrbArithmetic.Envelope
