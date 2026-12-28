import ChannelCeiling

/-! ## All available observations at the final site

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

/-- A finite list of all Boolean observations already held at the final site. -/
abbrev Tests (V : View Plane E) := { g : E → Bool // V.center.Holds finalSite g }

def key (V : View Plane E) (e : E) (g : Tests V) := g.val e

lemma held [Finite E] (V : View Plane E) : V.center.Holds finalSite (key V) :=
  View.Holds.pi (x:=fun g : Tests V => g.val) (fun g => g.property)

theorem agree {e u : E} (eq : key V e = key V u)
    (g : E → X) (h : V.center.Holds finalSite g) : g e = g u := by
  let f : X → Bool := fun x => decide (x = g u)
  have t := congrFun eq (⟨f ∘ g,h.map f⟩ : Tests V)
  change f (g e) = f (g u) at t
  simpa [f] using t

theorem holds_iff [Finite E] (g : E → X) :
    V.center.Holds finalSite g ↔ ∀ e u, key V e = key V u → g e = g u :=
  ⟨fun h _ _ e => agree e g h,fun h => (held V).of_fiber h⟩

/-- The set of distinct answer values consistent with a given observation. -/
def fibre (g : E → Y) (f : E → X) (b : Y) : Set X := f '' {u | g u = b}

lemma finite [Finite E] (g : E → Y) (f : E → X) (b : Y) : (fibre g f b).Finite :=
  Set.finite_range f |>.subset fun _ ⟨e,_,he⟩ => ⟨e,he⟩

lemma encode [Finite E] (g : E → Y) (f : E → X) {M : ℕ}
    (bound : ∀ b, Nat.card (fibre g f b) ≤ M) :
    ∃ c : E → Fin M, ∀ e u, g e = g u → c e = c u → f e = f u := by
  have emb (b : Y) : Nonempty (fibre g f b ↪ Fin M) := by
    let := (finite g f b).fintype
    apply Function.Embedding.nonempty_of_card_le
    simpa only [Nat.card_eq_fintype_card,Fintype.card_fin] using bound b
  let k (b : Y) := Classical.choice (emb b)
  refine ⟨fun e => k (g e) ⟨f e,e,rfl,rfl⟩,?_⟩
  intro e u h h'
  have he : k (g u) ⟨f e,e,h,rfl⟩ = k (g u) ⟨f u,u,rfl,rfl⟩ := by
    refine Eq.trans ?_ h'
    exact (show ∀ b (p : g e = b), k b ⟨f e,e,p,rfl⟩ = k (g e) ⟨f e,e,rfl,rfl⟩ by
      intro b p
      subst b
      rfl) _ h
  exact congrArg Subtype.val ((k (g u)).injective he)

#print axioms held
#print axioms agree
#print axioms holds_iff
#print axioms encode
end OrbArithmetic.Residual
