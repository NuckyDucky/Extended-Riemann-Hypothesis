import TowerStart

/-! ## Preservation of tags, holding costs, and comparison views under a shift

Uses the Prime Orb arithmetic library and OpenAI math revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
noncomputable section
namespace OrbArithmetic.Tower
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
open OrbArithmetic.Half (Frame)
variable {D : ℕ} {r : ReadFrame} {X : Type} [Finite X] [Nonempty X] {n : ℕ}

open private low_sum charge_sum from OrbPrior
variable {F : Type} {d : Digit s} {pr : Prec d}
variable {slots j : ℕ} {R c mass cost M : ℝ} {hm : 0 ≤ M}
variable {B : View Plane X} {u : X → Fin n → ZMod (Q.q^slots)}

lemma scale_fit {h : ℝ}
    (fit : exp (widthAt (fixed 0 M hm) Q s d.j) + exp h ≤
      exp (widthAt (fixed 0 M hm) Q s (d.j+1)))
    (hr : s.N*Q.c + M + (j*Q.c - d.j*Q.c + 2*Q.C) ≤ R)
    (hc : credit s.N d.j ≤ c) :
    exp (R+c) + exp (j*Q.c - d.j*Q.c + 2*Q.C + h) ≤ exp (R+(c+delta s d.j)) := by
  let t := R + c - (s.N*Q.c + M + credit s.N d.j)
  have he := mul_le_mul_of_nonneg_left fit (exp_pos t).le
  rw [mul_add,← Real.exp_add,← Real.exp_add,← Real.exp_add] at he
  have h₀ : t + widthAt (fixed 0 M hm) Q s d.j = R+c := by
    change t + (s.N*Q.c + M + credit s.N d.j) = _
    exact sub_add_cancel _ _
  have h₁ : t + widthAt (fixed 0 M hm) Q s (d.j+1) = R+(c+delta s d.j) := by
    change t + (s.N*Q.c + M + credit s.N (d.j+1)) = _
    unfold t delta
    ring
  rw [h₀,h₁] at he
  refine (add_le_add le_rfl (exp_le_exp.mpr ?_)).trans he
  unfold t
  linarith only [hr,hc]

omit [Nonempty X] in
lemma Reach.step {height : ℝ} [ReadKnowledge]
    [Finite F] [Nonempty F] {W : View Plane F}
    {κ : Type} [Fintype κ] {b : κ → Low Q F} {o z : Fin n → F → 𝓞 K}
    (reach : Reach R slots Q s H J D r n j c mass B u)
    (hr : Frame s r) (hj : d.j ≤ j)
    (bound : s.N*Q.c + M + (j*Q.c - d.j*Q.c + 2*Q.C) ≤ R)
    (hc : credit s.N d.j ≤ c)
    (fit : exp (widthAt (fixed 0 M hm) Q s d.j) + exp height ≤
      exp (widthAt (fixed 0 M hm) Q s (d.j+1)))
    (digit : Half.Flex Q H J D d pr height r.F W b o z)
    (cheap : LowOK W n b cost ((s.m:ℝ)^D)) :
    Reach R slots Q s H J D r n (j+1) (c+delta s d.j) (mass+cost) B u := by
  obtain ⟨E, _, _, ι, _, V, a, y, w, proj, prog⟩ := reach
  let lows : ι ⊕ κ → Low Q (E × F) :=
    Sum.elim (fun i => (a i).comap Prod.fst) (fun j => (b j).comap Prod.snd)
  have hfst : V.comap Prod.fst ≤ (V.prod W).center := le_sup_left.trans le_sup_left
  have hsnd : W.comap Prod.snd ≤ (V.prod W).center := le_sup_right.trans le_sup_left
  refine ⟨E × F, inferInstance, inferInstance, ι ⊕ κ, inferInstance,
    V.prod W, lows, fun i => y i ∘ Prod.fst, fun i t => w i t.1 + Q.quot j d.j * z i t.2, proj ∘ Prod.fst, {
      base := fun _ _ _ h => prog.base h.1
      high i e := prog.high i e.1
      low := ?_
      has i u hu := fun _ _ h => prog.has i u hu h.1
      output i t := prog.output i t.1
      width i t := (prog.width i t.1).add_of_le ((Q.width_quot _ _).mul (digit.height i t.2))
        (scale_fit fit bound hc)
      tag := ?_
      onto := prog.onto.comp (fun e => ⟨(e,Classical.arbitrary F),rfl⟩)
      price := ?_
    }⟩
  · rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact low_sum (prog.low.pull hfst) (cheap.pull hsnd) (by positivity) (by positivity)
  · -- Tag on `(w+z)-y` by separate tests on the two factors.
    intro k _ A t ht i P hs
    change A.Pass _ (t.eval (w i ∘ Prod.fst + Q.quot j d.j • (z i ∘ Prod.snd) - _)) _
    rw [add_sub_right_comm, map_add]
    apply SpectralAlgebra.Pass.add
    · exact prog.tag (t.project _) (ht.project_of_mem hfst fun j => ⟨.inl j, rfl⟩) i P hs
    · rw [CoreTest.eval_smul]
      exact (digit.tag (t.project _) (ht.project_of_mem hsnd fun i => ⟨.inr i, rfl⟩) i P hs).smul _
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
    have hrw := collect_move hj hr digit.standalone digit.peel (V.withLows a ⊔ U.comap proj) w
    linear_combination prog.price U + digit.birth + hrw + (n : ℝ) * schedule d pr D j c

#print axioms scale_fit
#print axioms Reach.step
end OrbArithmetic.Tower
