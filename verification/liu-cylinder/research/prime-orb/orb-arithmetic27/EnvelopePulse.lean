import EnvelopePair
import WingLows

/-! ## The actual low pulse has one visible digit and one hidden digit per lane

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

open Resonance Resonance.Spread
variable {p : Params Q.q}

/-- The actual low values before copies are made, in all lanes together. -/
def lowVector [Fintype ι] (a : ι → Low Q E) (e : E) := fun j => (a j).x e

def Packed [Fintype ι] (a : ι → Low Q E) : Prop :=
  Set.range (lowVector a) = Set.range (fun z : ι → ZMod Q.q × ZMod Q.q => encode Q ∘ z)

lemma transferred [Fintype ι] {f : F → E} (onto : Function.Surjective f) (h : Packed a) :
    Packed (fun j => (a j).comap f) := by
  unfold Packed
  change Set.range (lowVector a ∘ f) = _
  apply Eq.trans _ h
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨f z,rfl⟩
  · rintro ⟨u,rfl⟩
    obtain ⟨z,rfl⟩ := onto u
    exact ⟨z,rfl⟩

lemma Packed.each [Fintype ι] (h : Packed a) (j : ι) : Pair (a j) := by
  ext w
  constructor
  · rintro ⟨e,rfl⟩
    have hm : lowVector a e ∈ Set.range (lowVector a) := Set.mem_range_self _
    rw [h] at hm
    obtain ⟨z,he⟩ := hm
    exact ⟨z j,congrFun he j⟩
  · rintro ⟨z,rfl⟩
    have hm : encode Q ∘ (fun _ : ι => z) ∈ Set.range (lowVector a) := by
      rw [h]
      exact ⟨_,rfl⟩
    obtain ⟨e,he⟩ := hm
    exact ⟨e,congrFun he j⟩

lemma Packed.joint [Fintype ι] (h : Packed a) :
    Nat.card (Set.range (lowVector a)) = (Q.q^2)^Fintype.card ι := by
  have hi : Function.Injective (fun z : ι → ZMod Q.q × ZMod Q.q => encode Q ∘ z) :=
    fun _ _ e => funext fun j => encode_injective Q (congrFun e j)
  rw [h,Nat.card_congr (Equiv.ofInjective _ hi).symm,Nat.card_eq_fintype_card,
    Fintype.card_fun,Fintype.card_prod,ZMod.card,pow_two]

theorem entry (p : Params Q.q) (s : Scale Q.q sa) (n : ℕ) :
    Packed (Spread.Entry.lows (n:=n) Q p s) := by
  ext w
  constructor
  · rintro ⟨e,rfl⟩
    exact ⟨fun j => (e.2 j,e.1.1 j),rfl⟩
  · rintro ⟨z,rfl⟩
    exact ⟨((fun j => (z j).2,1),fun j => (z j).1),rfl⟩

theorem realized (r : Spread.Realization Q p n) (s : Scale Q.q sa) :
    Packed (r.lows s) :=
  transferred r.born.surj (entry p s n)

theorem pulse (r : Spread.Realization Q p n) (s : Scale Q.q sa) (j : Fin n) :
    fullCount (r.lows s j) = Q.q^2 ∧
    Nat.card (Set.range (r.lows s j).res) = Q.q ∧
    (∀ u, Nat.card (valuesAt (r.lows s j) u) = Q.q) ∧
    hidden (r.lows s j) = log Q.q ∧ surplus (r.lows s j) = (r.lows s j).charge := by
  have h := (realized r s).each j
  exact ⟨h.card,h.residue,h.layer,h.hidden_eq,h.surplus_eq⟩

#print axioms entry
#print axioms realized
#print axioms Packed.joint
#print axioms pulse
end OrbArithmetic.Envelope
