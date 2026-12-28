import SpanAllowed

/-! ## Keeping the original low budget through addition and the carry

Uses the OpenAI math plane and price API, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
noncomputable section
namespace OrbArithmetic.Span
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
  {B U : View Plane X} {u v : X → Fin n → ZMod (Q.q^slots)}
open OrbArithmetic.Channel
open DigitSum
open private low_sum from OrbPrior
variable [Finite X] {w : Fin n → E → 𝓞 K}

lemma combine [Finite E] [Finite F] [Fintype ι] [Fintype κ] {I : ℕ}
    (one : Result Q s G J C slots l B u V a y proj)
    (two : Result Q s G J C slots l' V (v ∘ proj) W b z next)
    (lo : Sectors.Half (Q:=Q) s I n V a)
    (hi : Sectors.Half (Q:=Q) s I n W b) :
    Pair Q s G J I slots (l+l') B u v W (stack a b next)
      (fun i => y i ∘ next) z (proj ∘ next) := by
  have p := stack_result (v:=v) one two
  refine ⟨?_,p.bound,p.bound',p.high₁,p.high₂,p.tag,p.onto,p.price⟩
  have link : V.comap next ≤ W.center := two.base.trans le_sup_left
  unfold Sectors.Half at lo hi
  simpa only [stack,add_halves] using low_sum (lo.pull link) hi (by positivity) (by positivity)

lemma finish [Finite E] [Fintype ι] (h : Pair Q s G J C slots l B u v V a y w proj) :
    ∃ (W : View Plane E) (o : Fin n → E → 𝓞 K), Allowed Q s C (overhead Q slots) W a o ∧
      (∀ i e, WidthLE (o i e) (limit slots Q s.m)) ∧
      (∀ i e, high Q s.m slots (o i e) = u (proj e) i + v (proj e) i) ∧
      ∀ U : View Plane X, J.center (B ⊔ U) - G.center B - n * (l + cost Q) ≤
        J.center (W.withLows a ⊔ U.comap proj) - G.center W - charge a := by
  choose p o hw hh he using fun i e => normalize (y i e) (w i e) (h.bound i e) (h.bound' i e)
  let c : E → Fin n → Packet Q := fun e i => p i e
  let W := V ⊔ View.copy axis c
  have inc : V ≤ W.center := le_sup_left.trans le_sup_left
  have hy := Radix.limit_eq slots Q s.m
  refine ⟨W,o,⟨?_,fun i e => (hw i e).mono hy.le,?_⟩,hw,?_,?_⟩
  · exact h.low.pull (f := id) inc
  · intro k _ A t ht i P hP
    have haxis : ((3 / 4 : ℝ) : EReal) < P.coord axis := by
      have hx : P.coord axis = P.s := by
        unfold Momentum.s
        apply congrArg P.coord
        ext j
        fin_cases j <;> simp
      rw [hx,hP]
      exact EReal.coe_lt_coe_iff.mpr (by norm_num : (3:ℝ) / 4 < 1)
    have eq : o i = y i + w i - (fun e => correction Q s.m slots (c e i)) := funext (he i)
    rw [eq,map_sub]
    refine (h.tag t (ht.mono inc) i P hP).sub (ht.available.pass (View.Has.holds ?_) haxis)
    intro e e' rel
    exact congrArg (fun w => correction Q s.m slots (w i)) (show c e = c e' from rel.1.2 rfl)
  · intro i e
    rw [hh,h.high₁,h.high₂]
  intro U
  have hJ : J.center (V.withLows a ⊔ U.comap proj) ≤ J.center (W.withLows a ⊔ U.comap proj) := by
    apply J.center_mono
    exact fun _ _ _ rel => ⟨⟨rel.1.1.1,rel.1.2⟩,rel.2⟩
  have hH := (G.center_sup_le V _).trans
    (add_le_add le_rfl (G.center_copy_le axis c))
  have w₀ := OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.width_pair 0 axis
  rw [dist_zero_left,norm_axis] at w₀
  have hH' : G.center (V ⊔ View.copy axis c) ≤
      G.center V + log (Nat.card (Fin n → Packet Q)) := by
    refine hH.trans_eq (congrArg (_ + ·) ?_)
    refine Eq.trans ?_ ((congrArg (· * log (Nat.card (Fin n → Packet Q))) w₀).trans (one_mul _))
    congr 2
    ext x
    simp
  rw [log_card_fin_fun] at hH'
  change G.center W ≤ G.center V + n * cost Q at hH'
  linear_combination h.price U + hJ + hH'

#print axioms combine
#print axioms finish
end OrbArithmetic.Span
