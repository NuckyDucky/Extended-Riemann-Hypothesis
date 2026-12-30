import SectorTest

/-! ## Sum two admissible signals while retaining a single lane count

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

open private low_sum from OrbPrior

def lows (a : ι → Low Q E) (b : κ → Low Q F) : ι ⊕ κ → Low Q (E × F) :=
  Sum.elim (fun i => (a i).comap Prod.fst) (fun i => (b i).comap Prod.snd)

def together (y : Fin n → E → 𝓞 K) (z : Fin n → F → 𝓞 K) : Fin n → E × F → 𝓞 K :=
  fun i => y i ∘ Prod.fst + z i ∘ Prod.snd

variable [Fintype ι] [Fintype κ]

def Half (s : Scale Q.q sa) (C n : ℕ) (V : View Plane E) (a : ι → Low Q E) :=
  LowOK V n a ((s.m:ℝ)^2 * (s.b:ℝ)^50 / 2) ((s.m:ℝ)^C / 2)

lemma total (a : ι → Low Q E) (b : κ → Low Q F) :
    charge (lows a b) = charge a + charge b := by
  unfold charge lows
  rw [Fintype.sum_sum_type]
  rfl

lemma combine_views (V : View Plane E) (W : View Plane F) (a : ι → Low Q E) (b : κ → Low Q F) :
    (V.prod W).withLows (lows a b) = (V.withLows a).prod (W.withLows b) := by
  ext u e f
  constructor
  · rintro ⟨⟨hv,hw⟩,hab⟩
    exact ⟨⟨hv,fun i => hab (.inl i)⟩, hw,fun i => hab (.inr i)⟩
  · rintro ⟨⟨hv,ha⟩,hw,hb⟩
    exact ⟨⟨hv,hw⟩,Sum.forall.mpr ⟨ha,hb⟩⟩

lemma half_fits (va : Half (Q:=Q) s C n V a) (wb : Half (Q:=Q) s C n W b) :
    LowOK (V.prod W) n (lows a b) ((s.m:ℝ)^2 * (s.b:ℝ)^50) ((s.m:ℝ)^C) := by
  have hfst : V.comap Prod.fst ≤ (V.prod W).center := le_sup_left.trans le_sup_left
  have hsnd : W.comap Prod.snd ≤ (V.prod W).center := le_sup_right.trans le_sup_left
  unfold Half at va wb
  simpa only [lows,add_halves] using low_sum (va.pull hfst) (wb.pull hsnd) (by positivity) (by positivity)

lemma tag_pair (v : Admissible Q s C V a y) (w : Admissible Q s C W b z)
    (va : Half (Q:=Q) s C n V a) (wb : Half (Q:=Q) s C n W b)
    {B : ℝ} (width : ∀ j e, WidthLE (y j e) B) (width' : ∀ j e, WidthLE (z j e) B)
    (fit : B + log 2 ≤ s.m * Q.c + C * √(log s.m)) :
    Admissible Q s C (V.prod W) (lows a b) (together y z) ∧
      ∀ j e, WidthLE (together y z j e) (B + log 2) := by
  have narrow (j : Fin n) (e : E × F) : WidthLE (together y z j e) (B + log 2) := by
    have h := (width j e.1).add (width' j e.2)
    rwa [max_self] at h
  refine ⟨⟨half_fits va wb,fun j e => (narrow j e).mono fit,?_⟩,narrow⟩
  intro k _ A t ht i P hs
  have hfst : V.comap Prod.fst ≤ (V.prod W).center := le_sup_left.trans le_sup_left
  have hsnd : W.comap Prod.snd ≤ (V.prod W).center := le_sup_right.trans le_sup_left
  rw [together,map_add]
  exact SpectralAlgebra.Pass.add
    (v.tag (t.project _) (ht.project_of_mem hfst fun j => ⟨.inl j,rfl⟩) i P hs)
    (w.tag (t.project _) (ht.project_of_mem hsnd fun j => ⟨.inr j,rfl⟩) i P hs)

#print axioms total
#print axioms combine_views
#print axioms half_fits
#print axioms tag_pair
end OrbArithmetic.Sectors
