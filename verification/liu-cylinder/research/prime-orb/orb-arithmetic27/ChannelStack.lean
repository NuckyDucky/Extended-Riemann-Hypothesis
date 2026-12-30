import ChannelEnd

/-! ## Two realizations on the same observation space

Uses the OpenAI math plane and price API, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
noncomputable section
namespace OrbArithmetic.Channel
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
open OrbArithmetic.Radix (limit limit_eq)
open OrbArithmetic.Sectors (high mirror flipLow)
variable {G : ColdPrice K} {J : ColdPrice (ZMod Q.q)} {slots m : ℕ}
  {l l' : ℝ} {proj : E → X} {next : F → E}
  {B : View Plane X} {u v : X → Fin n → ZMod (Q.q^slots)}

lemma twice (V : View Plane E) : (V.map reflY).map reflY = V := by
  rw [View.map_map, show ⇑reflY ∘ ⇑reflY = id from funext reflY_reflY, View.map_id]

lemma Result.turn [Finite X] [Finite E] [Fintype ι]
    (h : Result Q s (mirror G) (mirror J) C slots l (B.map reflY) u V a y proj) :
    Result Q s G J C slots l B u (V.map reflY) (flipLow ∘ a) y proj := by
  refine ⟨Sectors.mirror_tag h.adm, Sectors.low_ok h.half, ?_, h.bound,h.high,h.onto,?_⟩
  · simpa only [View.comap_map,twice] using View.map_mono h.base reflY
  intro U
  have hp := h.price (U.map reflY)
  rw [Sectors.center,Sectors.center,Sectors.center,Sectors.center,
    View.map_sup,twice,twice,View.map_sup,Sectors.with_lows,View.comap_map,twice] at hp
  rwa [Sectors.total_charge]

open private low_sum charge_sum from OrbPrior

def stack (a : ι → Low Q E) (b : κ → Low Q F) (g : F → E) : ι ⊕ κ → Low Q F :=
  Sum.elim (fun i => (a i).comap g) b

variable [Finite X] in
structure Pair (Q : DigitPrime K) (s : Scale Q.q sa) (G : ColdPrice K) (J : ColdPrice (ZMod Q.q))
    (C slots : ℕ) (loss : ℝ) (B : View Plane X) (u v : X → Fin n → ZMod (Q.q^slots))
    {F ι : Type} [Finite F] [Fintype ι] (W : View Plane F)
    (a : ι → Low Q F) (y z : Fin n → F → 𝓞 K) (g : F → X) : Prop where
  low : LowOK W n a ((s.m : ℝ)^2 * (s.b : ℝ)^50) ((s.m : ℝ)^C)
  bound : ∀ i e, WidthLE (y i e) (limit slots Q s.m)
  bound' : ∀ i e, WidthLE (z i e) (limit slots Q s.m)
  high₁ : ∀ i e, high Q s.m slots (y i e) = u (g e) i
  high₂ : ∀ i e, high Q s.m slots (z i e) = v (g e) i
  tag {k : Type} [Field k] {A : SpectralAlgebra k s.m}
      (t : TagTest Q s A F) (good : t.Good W a) (i : Fin n) (P : Momentum) (hs : P.s = 1) :
      A.Pass s.m (t.eval (y i + z i)) P
  onto : Function.Surjective g
  price (U : View Plane X) : J.center (B ⊔ U) - G.center B - n * loss ≤
    J.center (W.withLows a ⊔ U.comap g) - G.center W - charge a

lemma stack_result [Finite X] [Finite E] [Finite F] [Fintype ι] [Fintype κ]
    (one : Result Q s G J C slots l B u V a y proj)
    (two : Result Q s G J C slots l' V (v ∘ proj) W b z next) :
    Pair Q s G J C slots (l+l') B u v W (stack a b next)
      (fun i => y i ∘ next) z (proj ∘ next) := by
  have link : V.comap next ≤ W.center := two.base.trans le_sup_left
  refine ⟨?_,fun i e => one.bound i (next e),two.bound,fun i e => one.high i (next e),two.high,?_,one.onto.comp two.onto,?_⟩
  · have h := one.half
    have h' := two.half
    unfold Sectors.Half at h h'
    simpa only [stack,add_halves] using low_sum (h.pull link) h' (by positivity) (by positivity)
  · intro k _ A t ht i P hs
    rw [map_add]
    refine SpectralAlgebra.Pass.add
      (one.adm.tag (t.project _) (ht.project_of_mem link fun j => ⟨.inl j,rfl⟩) i P hs) ?_
    have self : W.comap id ≤ W.center := le_sup_left
    exact two.adm.tag (t.project _) (ht.project_of_mem self fun j => ⟨.inr j,rfl⟩) i P hs
  · intro U
    have low : V ≤ V.withLows a := fun _ _ _ h => h.1
    have h := two.price (V.withLows a ⊔ U.comap proj)
    rw [sup_eq_right.mpr (low.trans le_sup_left)] at h
    have hh : W.withLows b ⊔ (V.withLows a ⊔ U.comap proj).comap next ≤
        W.withLows (stack a b next) ⊔ U.comap (proj ∘ next) := by
      rintro _ _ _ ⟨⟨hw,hab⟩,hu⟩
      exact ⟨⟨hw,fun j => hab (.inr j)⟩,⟨two.base hw,fun j => hab (.inl j)⟩,hu⟩
    have hi := J.center_mono hh
    have he : charge (stack a b next) = charge a + charge b := by
      unfold stack
      rw [charge_sum,charge_comap]
    rw [he]
    linear_combination one.price U + h + hi

#print axioms Result.turn
#print axioms stack_result
end OrbArithmetic.Channel
