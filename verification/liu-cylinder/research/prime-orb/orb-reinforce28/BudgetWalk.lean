import BudgetSeeds
import ChannelEnd

/-! ## Reprice the same stepwise construction

The unchanged tensor operations come from ChannelWord and ChannelStep.
The price invariant alone is strengthened.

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
open OrbArithmetic.Half (Frame)
variable {D : ℕ} {r : ReadFrame} {X : Type} [Finite X] [Nonempty X] {n : ℕ}


open PrimeOrb.Reserve
open private Half.payment Half.read_flex from WingFlex
open private low_sum charge_sum from OrbPrior

def startDebit (Q : DigitPrime K) (s : Scale Q.q sa) :=
  (s.m:ℝ) * (s.N:ℝ)⁻¹ * log Q.q

def budgetQuota (Q : DigitPrime K) (s : Scale Q.q sa) (D j : ℕ) :=
  (j:ℝ) * log Q.q * (1/2) - account (offset Q.q) s.N j * penalty Q D - startDebit Q s

lemma step_account {d : Digit s} {pr : Prec d} (hp : Half.Fast pr) :
    account (offset Q.q) s.N d.j + pr.τ ≤ account (offset Q.q) s.N (↑(d.j+1:ℕ)) := by
  rw [Nat.cast_add,Nat.cast_one]
  apply advance (offset_one Q.q_one_lt)
  · exact_mod_cast d.lt
  · exact_mod_cast s.m_pos.trans_le s.m_le_N
  · have hc := pr.credit_le
    unfold credit at hc
    rwa [Nat.cast_add,Nat.cast_one] at hc
  · intro hn
    apply hp
    intro h
    apply hn
    unfold Digit.low at h
    exact_mod_cast h

lemma budget_schedule (Q : DigitPrime K) (D : ℕ) {s : Scale Q.q sa}
    (d : Digit s) (pr : Prec d) (hp : Half.Fast pr) :
    budgetQuota Q s D (d.j+1) + D * pr.τ ^ 2 ≤ budgetQuota Q s D d.j + Half.payment Q D pr := by
  have hloss : D * pr.τ ^ 2 ≤ pr.τ * D := by
    rw [mul_comm pr.τ]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact pow_le_of_le_one pr.pos.le pr.one (by decide)
  have hcredit := mul_le_mul_of_nonneg_right (step_account (Q:=Q) hp) (penalty_nonneg Q D)
  unfold penalty at hcredit
  unfold budgetQuota penalty Half.payment
  push_cast at hcredit ⊢
  linear_combination hcredit + hloss

variable (p : Plan) (slots : ℕ)
structure BudgetProgress (s : Scale Q.q sa) (H : ColdPrice K) (J : ColdPrice (ZMod Q.q))
    (D : ℕ) (r : ReadFrame) (j : ℕ) (B : View Plane X) (u : X → Fin n → ZMod (Q.q^slots))
    {E : Type} [Finite E] (V : View Plane E) {ι : Type} [Fintype ι] (lows : ι → Low Q E)
    (y w : Fin n → E → 𝓞 K) (proj : E → X) : Prop where
  base : B.comap proj ≤ V
  high (i e) : Sectors.high Q s.m slots (y i e) = u (proj e) i
  low : LowOK V n lows
    ((j : ℝ) * ((s.m : ℝ) * (s.b : ℝ) ^ 10))
    ((j : ℝ) * (s.m : ℝ) ^ D)
  has (i) (u) (hu : u ∈ r.anchors) : V.Has u (y i)
  output (i e) : WidthLE (y i e) (limit slots Q s.m)
  width (i e) : WidthLE (w i e) (widthAt p Q s j)
  tag {k : Type} [Field k] {A : SpectralAlgebra k s.m}
      (t : TagTest Q s A E) (good : t.Good V lows)
      (i : Fin n) (P : Plane) (hs : P 0 = 1) :
    A.Pass s.m (t.eval (w i - y i)) (Momentum.of P)
  onto : Function.Surjective proj
  price (U : View Plane X) :
    J.center (B ⊔ U) - H.center B + n * budgetQuota Q s D j ≤
      J.center (V.withLows lows ⊔ U.comap proj) - H.center V - charge lows +
      J.readCost (V.withLows lows ⊔ U.comap proj) (residue Q j w) r.F

def BudgetReach (Q : DigitPrime K) (s : Scale Q.q sa) (H : ColdPrice K) (J : ColdPrice (ZMod Q.q))
    (D : ℕ) (r : ReadFrame) (n j : ℕ) (B : View Plane X) (u : X → Fin n → ZMod (Q.q^slots)) : Prop :=
  ∃ (E : Type) (_ : Finite E) (_ : Nonempty E) (ι : Type) (_ : Fintype ι)
    (V : View Plane E) (lows : ι → Low Q E)
    (y w : Fin n → E → 𝓞 K) (proj : E → X), BudgetProgress p slots s H J D r j B u V lows y w proj

theorem budget_start [FiniteRead]
    (fit : limit slots Q s.m ≤ widthAt p Q s s.m) (hr : Frame s r)
    (B : View Plane X) (u : X → Fin n → ZMod (Q.q^slots)) (held : ∀ t ∈ r.anchors, B.Has t u) :
    BudgetReach p slots Q s H J D r n s.m B u := by
  let L := Fin n → ZMod (Q.q^s.m)
  let y := fun i (e : L × X) => AxisRadix.join Q (e.1 i) (u e.2 i)
  let V := (View.copies r.anchors (id : L → L)).prod B
  let a : Empty → Low Q (L × X) := Empty.elim
  have hw : ∀ i e, WidthLE (y i e) (limit slots Q s.m) := fun i e => AxisRadix.width Q _ _
  refine ⟨L × X, inferInstance, inferInstance, Empty, inferInstance, V, a, y, y, Prod.snd, {
      base := le_sup_right
      high := ?_
      low := ?_
      has := ?_
      output := hw
      width i e := (hw i e).mono fit
      tag _ _ _ _ _ := by simp
      onto x := ⟨(0,x),rfl⟩
      price := ?_
    }⟩
  · intro i e
    unfold y Sectors.high
    rw [AxisRadix.packed_read, Nat.add_mul_div_left _ _ (pow_pos Q.q_pos _),
      Nat.div_eq_of_lt (e.1 i).val_lt,zero_add,ZMod.natCast_zmod_val]
  · constructor
    · exact fun i => i.elim
    · rw [Fintype.sum_empty]; positivity
    · rw [Fintype.card_empty, Nat.cast_zero]; positivity
    all_goals exact fun i => i.elim
  · intro i t ht e e' h
    have he : e.1 = e'.1 := h.1 ht
    have hu : u e.2 = u e'.2 := held t ht h.2
    simp only [y,he,hu]
  intro U
  have prod : V.withLows a ⊔ U.comap Prod.snd =
      (View.copies r.anchors (id : L → L)).prod (B ⊔ U) := by
    ext
    constructor
    · rintro ⟨⟨⟨h,b⟩,_⟩,t⟩
      exact ⟨h,b,t⟩
    · rintro ⟨h,b,t⟩
      exact ⟨⟨⟨h,b⟩,fun i => i.elim⟩,t⟩
  have e : residue Q s.m y = id ∘ Prod.fst := funext fun _ => funext fun _ => AxisRadix.prefix_read Q _ _
  rw [prod,e,J.readCost_prod_fst,J.readCost_diag,J.center_prod]
  unfold V L
  rw [H.center_prod, Price.center_copies_width, Price.center_copies_width, log_card_vec,
    charge,Fintype.sum_empty,sub_zero]
  have block := hr.integral

  unfold budgetQuota startDebit
  have hq := log_q_pos Q
  have hn : 0 < (s.N:ℝ) := by exact_mod_cast s.m_pos.trans_le s.m_le_N
  have hold := mul_nonneg (PrimeOrb.Reserve.nonneg (offset_one Q.q_one_lt)
    (show (s.m:ℝ) ≤ s.N by exact_mod_cast s.m_le_N) hn) (penalty_nonneg Q D)
  linear_combination (n : ℝ) * s.m * log Q.q * block + (n : ℝ) * hold

variable {F : Type} {d : Digit s} {pr : Prec d}
variable {B : View Plane X} {u : X → Fin n → ZMod (Q.q^slots)}
omit [Nonempty X] in
lemma BudgetReach.flex {height : ℝ} [ReadKnowledge]
    [Finite F] [Nonempty F] {W : View Plane F}
    {κ : Type} [Fintype κ] {b : κ → Low Q F} {o z : Fin n → F → 𝓞 K}
    (reach : BudgetReach p slots Q s H J D r n d.j B u)
    (fit : exp (widthAt p Q s d.j) + exp height ≤ exp (widthAt p Q s (d.j+1))) (hr : Frame s r)
    (fast : Half.Fast pr) (digit : Half.Flex Q H J D d pr height r.F W b o z) :
    BudgetReach p slots Q s H J D r n (d.j + 1) B u := by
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
    linear_combination prog.price U + digit.birth + hrw + (n : ℝ) * budget_schedule Q D d pr fast

attribute [local instance] readKnowledge
theorem budget_steps [FiniteRead] {M : ℝ} {hm : 0 ≤ M}
    (hr : Frame s r) (bound : overhead Q slots ≤ s.m * Q.c)
    (hdigits : ∀ d : Digit s, Half.BudgetDigit Q H J D (fixed 0 M hm) d r.F n)
    (B : View Plane X) (u : X → Fin n → ZMod (Q.q^slots)) (held : ∀ t ∈ r.anchors, B.Has t u) :
    BudgetReach (fixed 0 M hm) slots Q s H J D r n s.N B u := by
  let p := fixed 0 M hm
  have hi := Radix.fits Q s slots 0 hm bound
  have full : ∀ j, s.m ≤ j → j ≤ s.N → BudgetReach p slots Q s H J D r n j B u := by
    intro j hlo
    induction j, hlo using Nat.le_induction with
    | base => exact fun _ => budget_start p slots hi hr B u held
    | succ j hlo ih =>
      intro hj
      obtain ⟨pr,w,fast,fit,_,_,_,_,_,_,_,_,_,digit⟩ := hdigits ⟨j,hlo,hj⟩
      exact BudgetReach.flex p slots (ih (Nat.le_of_lt hj)) fit hr fast digit
  exact full _ s.m_le_N le_rfl

#print axioms step_account
#print axioms budget_schedule
#print axioms budget_start
#print axioms BudgetReach.flex
#print axioms budget_steps
end OrbArithmetic.Channel
