import SectorCarry
import SectorFree

/-! ## Both independent prices survive summing the algebraic integers

Uses the OpenAI math plane and price API, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
noncomputable section
namespace OrbArithmetic.Sectors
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

open OrbArithmetic.Thin
variable {m slots : ℕ} {p : Plan} {D D' : Cell} {r t : ReadFrame}

def tops (Q : DigitPrime K) (m slots : ℕ) (y : Fin n → E → 𝓞 K) (e : E) (j : Fin n) :=
  high Q m slots (y j e)

def carries (Q : DigitPrime K) (m slots : ℕ) (y : Fin n → E → 𝓞 K)
    (z : Fin n → F → 𝓞 K) (e : E × F) (j : Fin n) :=
  pass Q m slots (y j e.1) (z j e.2)

variable {U : View Plane (E × F)}

lemma split
    (cover : ∀ P : Plane, depth P ≤ D.support P ∨ depth P ≤ D'.support P)
    (hx : ∀ i, U.center.HoldsOn D (y i ∘ Prod.fst))
    (hz : ∀ i, U.center.HoldsOn D' (z i ∘ Prod.snd))
    (hs : U.center.Has finalSite (tops Q m slots (together y z)))
    (hc : U.center.Has finalSite (carries Q m slots y z)) :
    U.Knows Q.q (tops Q m slots y ∘ Prod.fst) depth ∧
    U.Knows Q.q (tops Q m slots z ∘ Prod.snd) depth := by
  have step (j : Fin n) :
      U.Knows Q.q ((high Q m slots ∘ (y j ∘ Prod.fst)) +
        (high Q m slots ∘ (z j ∘ Prod.snd))) depth :=
    add_known (hs.holds.map (fun v => v j)) (hc.holds.map (fun v => v j))
  have one (j : Fin n) : U.Knows Q.q (high Q m slots ∘ (y j ∘ Prod.fst)) depth :=
    recover cover ((hx j).map (high Q m slots)) ((hz j).map (high Q m slots)) (step j)
  refine ⟨View.Knows.pi one,View.Knows.pi fun j => ?_⟩
  have h := (step j).sub (one j)
  rw [add_sub_cancel_left] at h
  exact h

variable [Finite E] [Nonempty E] [Finite F] [Nonempty F]

lemma two_centers (J : ColdPrice (ZMod Q.q)) {f : E → X} {g : F → X}
    (cover : ∀ P : Plane, depth P ≤ D.support P ∨ depth P ≤ D'.support P)
    (hx : ∀ i, V.center.HoldsOn D (y i)) (hz : ∀ i, W.center.HoldsOn D' (z i))
    (hf : ∀ e e', tops Q m slots y e = tops Q m slots y e' → f e = f e')
    (hg : ∀ l l', tops Q m slots z l = tops Q m slots z l' → g l = g l') :
    J.center (V ⊔ View.copy finalSite f) + J.center (W ⊔ View.copy finalSite g) ≤
      J.center (V.prod W ⊔ View.copy finalSite (tops Q m slots (together y z))) + n * log 2 / 100 := by
  let A := V.prod W ⊔ View.copy finalSite (tops Q m slots (together y z))
  let U := A ⊔ View.copy finalSite (carries Q m slots y z)
  have h : V.prod W ≤ U.center := le_sup_left.trans (le_sup_left.trans le_sup_left)
  have hv : V.comap Prod.fst ≤ U.center := le_sup_left.trans h
  have hw : W.comap Prod.snd ≤ U.center := le_sup_right.trans h
  obtain ⟨one,two⟩ := split (U:=U) (m:=m) (slots:=slots) (Q:=Q) (y:=y) (z:=z)
    cover (fun j => (hx j).pull_center hv) (fun j => (hz j).pull_center hw)
    (fun _ _ e => e.1.1.2 rfl) (fun _ _ e => e.1.2 rfl)
  rw [← J.center_prod]
  refine le_trans ?_ (copy_bits (V:=A) J (carries Q m slots y z))
  change _ ≤ J.center U
  rw [← free_both J one two]
  apply J.center_mono
  intro u e e' rel
  exact ⟨⟨rel.1.1.1.1.1, fun hu => hf _ _ (rel.1.2 hu)⟩,
    rel.1.1.1.1.2,fun hu => hg _ _ (rel.2 hu)⟩

#print axioms split
#print axioms two_centers
end OrbArithmetic.Sectors
