import SectorSplit

/-! ## The mirrored prices add, less one bit per lane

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

variable [Finite E] [Nonempty E] [Finite F] [Nonempty F] [Fintype ι] [Fintype κ] [NeZero n]

lemma add_price (G : ColdPrice K) (J : ColdPrice (ZMod Q.q))
    (cover : ∀ P : Plane, depth P ≤ D.support P ∨ depth P ≤ D'.support P)
    (hx : ∀ i, V.center.HoldsOn D (y i)) (hz : ∀ i, W.center.HoldsOn D' (z i)) :
    gain G J V a (Radix.codes p slots Q m y) + gain G J W b (Radix.codes p slots Q m z)
        - log 2 / 100 ≤
      jointGain G J (V.prod W) (lows a b) n (tops Q m slots (together y z)) := by
  have h := two_centers (V:=V.withLows a) (W:=W.withLows b) (y:=y) (z:=z) (m:=m)
    (slots:=slots) (f:=fun e i => Radix.codes p slots Q m y i e)
    (g:=fun e i => Radix.codes p slots Q m z i e) J cover
    (fun j => (hx j).mono (View.center_mono le_sup_left))
    (fun j => (hz j).mono (View.center_mono le_sup_left))
    (fun e e' e0 => funext fun j => congrArg (fun v : Word p => (v.val : 𝓞 K))
      (code_of_high (p:=p) (Q:=Q) (m:=m) (slots:=slots) (x:=y j e) (z:=y j e') (congrFun e0 j)))
    (fun e e' e0 => funext fun j => congrArg (fun v : Word p => (v.val : 𝓞 K))
      (code_of_high (p:=p) (Q:=Q) (m:=m) (slots:=slots) (x:=z j e) (z:=z j e') (congrFun e0 j)))
  have hn : 0 < (n : ℝ) := by exact_mod_cast NeZero.pos n
  unfold gain jointGain View.withFinal
  rw [combine_views,total,G.center_prod,← add_div,sub_le_iff_le_add,div_le_iff₀ hn,add_mul,
    div_mul_cancel₀ _ hn.ne']
  linarith only [h]

omit [Finite E] [Nonempty E] [Finite F] [Nonempty F] [Fintype ι] [Fintype κ] [NeZero n] in
omit [NumberField K] in
lemma held (ha : ∀ i u, u ∈ r.anchors → V.center.Has u (y i)) :
    ∀ i, V.center.HoldsOn r.cell (y i) :=
  fun j => View.holdsOn_hull_iff.mpr fun u hu => (ha j u hu).holds

lemma add_mirror (G : ColdPrice K) (J : ColdPrice (ZMod Q.q))
    (hr : r.Good) (ht : t.Good)
    (hx : ∀ i u, u ∈ r.anchors → V.center.Has u (y i))
    (hz : ∀ i u, u ∈ t.anchors → W.center.Has u (z i)) :
    gain G J V a (Radix.codes p slots Q m y) +
      gain (mirror G) (mirror J) W b (Radix.codes p slots Q m z) - log 2 / 100 ≤
      jointGain G J (V.prod (W.map reflY)) (lows a (flipLow ∘ b)) n
        (tops Q m slots (together y z)) := by
  rw [mirror_gain]
  exact add_price G J (opposite hr ht) (held hx) (fun j => reflect_on (held hz j))

#print axioms add_price
#print axioms add_mirror
end OrbArithmetic.Sectors
