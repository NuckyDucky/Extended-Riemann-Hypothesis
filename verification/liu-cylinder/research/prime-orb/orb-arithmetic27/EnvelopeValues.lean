import EnvelopeCore
import EnvelopeFree
import ChannelSaving

/-! ## The price allowed by the full low alphabets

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

variable {x α ℓ : ℝ} [Fintype ι] [Finite E]
def widthAt (α ℓ : ℝ) (t : Low Q E) :=
  (t.cell ⊔ Cell.seg (site α ℓ t)).width - t.cell.width

def fullCount (t : Low Q E) := Nat.card (Set.range t.x)

def full (α ℓ : ℝ) (t : Low Q E) := widthAt α ℓ t * log (fullCount t)

lemma enlarge [Nonempty E] (G : ColdPrice K) (held : ∀ j, V.center.HoldsOn (a j).cell (a j).x) :
    G.center (expand V a α ℓ) ≤ G.center V + ∑ j, full α ℓ (a j) := by
  let c : ∀ j, E → Set.range (a j).x := fun j => Set.rangeFactorization (a j).x
  have eq : ∀ j, View.copies {site α ℓ (a j)} (c j) = View.copy (site α ℓ (a j)) (a j).x := by
    intro j
    rw [View.copies_singleton]
    ext t u v
    rw [View.rel_copy,View.rel_copy]
    exact imp_congr_right fun _ => ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩
  have h := G.center_reveal_many V c (fun j => (a j).cell) (fun j => {site α ℓ (a j)})
    (fun j => (held j).of_fiber fun _ _ e => Subtype.ext e)
  simp only [eq,Cell.hull_singleton] at h
  exact h

variable {A : Type} [Field A] [IsAlgClosed A] {H : ColdPrice A}
  {i : K →+* A} {J : ColdPrice (ZMod Q.q)} [IsGalois ℚ K]
  [Nonempty E] [NeZero n]
attribute [local instance] Mask.law LocalData.envelope Sensors.law Gain.law readKnowledge

lemma price (pf : H.ProductFormulaAt i) (red : IsReduction (H.global i) Q.res J)
    (adm : Span.Allowed Q s C x V a y) (hl : ℓ ∈ s.core.carrier) (ha : 3/4 < α)
    (f : E → X) (hf : ∀ e e', (∀ j, y j e = y j e') → f e = f e') :
    J.center (expand V a α ℓ ⊔ View.copy finalSite f) ≤
      (H.restrict i).center V + ∑ j, full α ℓ (a j) := by
  have h : FreeTag Q (expand V a α ℓ) y := remove adm hl ha
  exact (FreeTag.cheap h (le_max_left 0 (s.m * Q.c + x))
    (fun j e => (adm.height j e).mono (le_max_right ..)) pf red f hf).trans
    (enlarge (α:=α) (ℓ:=ℓ) (a:=a) (H.restrict i) adm.low.holds)

open OrbArithmetic.Channel (widthGain)

def surplus (t : Low Q E) := widthGain t * (log (fullCount t) - log Q.q)

/-- Signed bound. A low with fewer than q values contributes a nonpositive term. -/
theorem values (pf : H.ProductFormulaAt i) (red : IsReduction (H.global i) Q.res J)
    (adm : Span.Allowed Q s C x V a y) (f : E → X)
    (hf : ∀ e e', (∀ j, y j e = y j e') → f e = f e') :
    jointGain (H.restrict i) J V a n f ≤ (∑ j, surplus (a j)) / n := by
  obtain ⟨ℓ,hl,α,ha,site_eq⟩ := at_dest s a
  have hv : V.withLows a ≤ expand V a α ℓ := by
    intro t e e' h
    exact ⟨h.1,fun j he => congrArg Q.res (h.2 j (he.trans (site_eq j).symm))⟩
  have paid := (J.center_mono (sup_le_sup hv le_rfl)).trans (price pf red adm hl ha f hf)
  have eq : ∀ j, surplus (a j) = full α ℓ (a j) - (a j).charge := by
    intro j
    rw [surplus,full,widthAt,site_eq j,Low.charge_eq,widthGain]
    ring
  simp_rw [eq]
  rw [Finset.sum_sub_distrib,jointGain,charge]
  exact div_le_div_of_nonneg_right (sub_le_sub (by linarith only [paid]) le_rfl) (by positivity)

#print axioms enlarge
#print axioms price
#print axioms values
end OrbArithmetic.Envelope
