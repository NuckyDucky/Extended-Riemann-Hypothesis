import ChannelWord

/-! ## Keeping the answer fixed throughout the digit induction

Uses the Prime Orb arithmetic library and OpenAI math revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
noncomputable section
namespace OrbArithmetic.Channel
open FieldTarget Filter NumberField Real
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes DigitSum Resonance Birth
open OAI.NumberTheory.Transcendence.Tensor (Plane)
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
set_option linter.concreteInstances false
variable {K : Type} [Field K] [NumberField K] {sa : ScaleParams}
variable {Q : DigitPrime K} {s : Scale Q.q sa} {H : ColdPrice K} {J : ColdPrice (ZMod Q.q)}
open OrbArithmetic.Thin

open OrbArithmetic.Radix (limit)
open OrbArithmetic.Half (Frame wordQuota)
variable {D : ℕ} {r : ReadFrame} {X : Type} [Finite X] [Nonempty X] {n : ℕ}

open private low_sum charge_sum from OrbPrior
open private Half.schedule Half.read_flex from WingFlex
variable {F : Type} (p : Plan) {d : Digit s} {pr : Prec d}
variable (slots : ℕ)
variable {B : View Plane X} {u : X → Fin n → ZMod (Q.q^slots)}
omit [Nonempty X] in
lemma Reach.flex {height : ℝ} [ReadKnowledge]
    [Finite F] [Nonempty F] {W : View Plane F}
    {κ : Type} [Fintype κ] {b : κ → Low Q F} {o z : Fin n → F → 𝓞 K}
    (reach : Reach p slots Q s H J D r n d.j B u)
    (fit : exp (widthAt p Q s d.j) + exp height ≤ exp (widthAt p Q s (d.j+1))) (hr : Frame s r)
    (digit : Half.Flex Q H J D d pr height r.F W b o z) :
    Reach p slots Q s H J D r n (d.j + 1) B u := by
  obtain ⟨E, _, _, ι, _, V, a, y, w, proj, prog⟩ := reach
  let lows : ι ⊕ κ → Low Q (E × F) :=
    Sum.elim (fun i => (a i).comap Prod.fst) (fun j => (b j).comap Prod.snd)
  have hfst : V.comap Prod.fst ≤ (V.prod W).center := le_sup_left.trans le_sup_left
  have hsnd : W.comap Prod.snd ≤ (V.prod W).center := le_sup_right.trans le_sup_left
  refine ⟨E × F, inferInstance, inferInstance, ι ⊕ κ, inferInstance,
    V.prod W, lows, fun i => y i ∘ Prod.fst, fun i t => w i t.1 + z i t.2, proj ∘ Prod.fst, {
      base := fun _ _ _ h => prog.base h.1
      high i e := prog.high i e.1
      low := ?_
      has i u hu := fun _ _ h => prog.has i u hu h.1
      output i t := prog.output i t.1
      width i t := (prog.width i t.1).add_of_le (digit.height i t.2) fit
      tag := ?_
      onto := prog.onto.comp (fun e => ⟨(e,Classical.arbitrary F),rfl⟩)
      price := ?_
    }⟩
  · rw [Nat.cast_add, Nat.cast_one, add_mul, add_mul, one_mul, one_mul]
    exact low_sum (prog.low.pull hfst) (digit.low.pull hsnd) (by positivity) (by positivity)
  · -- Tag on `(w+z)-y` by separate tests on the two factors.
    intro k _ A t ht i P hs
    change A.Pass _ (t.eval (w i ∘ Prod.fst + z i ∘ Prod.snd - _)) _
    rw [add_sub_right_comm, map_add]
    apply SpectralAlgebra.Pass.add
    · exact prog.tag (t.project _) (ht.project_of_mem hfst fun j => ⟨.inl j, rfl⟩) i P hs
    · exact digit.tag (t.project _) (ht.project_of_mem hsnd fun j => ⟨.inr j, rfl⟩) i P hs
  · intro U
    have hp :
        (V.prod W).withLows lows ⊔ U.comap (proj ∘ Prod.fst) =
        (V.withLows a ⊔ U.comap proj).prod (W.withLows b) := by
      ext
      constructor
      · rintro ⟨⟨⟨hv, hw⟩, hab⟩, hy⟩
        exact ⟨⟨⟨hv, fun i => hab (.inl i)⟩, hy⟩, hw, fun j => hab (.inr j)⟩
      · rintro ⟨⟨⟨hv, ha⟩, hy⟩, hw, hb⟩
        exact ⟨⟨⟨hv, hw⟩, Sum.forall.mpr ⟨ha, hb⟩⟩, hy⟩
    rw [hp, J.center_prod, H.center_prod]
    unfold lows
    rw [charge_sum, charge_comap, charge_comap]
    have hrw := Half.read_flex hr digit.standalone digit.peel (V.withLows a ⊔ U.comap proj) w
    linear_combination prog.price U + digit.birth + hrw + (n : ℝ) * Half.schedule p r Q D d pr

attribute [local instance] readKnowledge
theorem all_steps [FiniteRead] {M : ℝ} {hm : 0 ≤ M}
    (hr : Frame s r) (bound : overhead Q slots ≤ s.m * Q.c)
    (hdigits : ∀ d : Digit s, Half.Usable Q H J D (fixed 0 M hm) d r.F n)
    (B : View Plane X) (u : X → Fin n → ZMod (Q.q^slots)) (held : ∀ t ∈ r.anchors, B.Has t u) :
    Reach (fixed 0 M hm) slots Q s H J D r n s.N B u := by
  let p := fixed 0 M hm
  have hi := Radix.fits Q s slots 0 hm bound
  have full : ∀ j, s.m ≤ j → j ≤ s.N → Reach p slots Q s H J D r n j B u := by
    intro j hlo
    induction j, hlo using Nat.le_induction with
    | base => exact fun _ => start p slots rfl hi hr B u held
    | succ j hlo ih =>
      intro hj
      obtain ⟨pr,w,fit,_,_,_,_,_,_,_,_,_,digit⟩ := hdigits ⟨j,hlo,hj⟩
      exact Reach.flex p slots (ih (Nat.le_of_lt hj)) fit hr digit
  exact full _ s.m_le_N le_rfl

#print axioms Reach.flex
#print axioms all_steps
end OrbArithmetic.Channel
