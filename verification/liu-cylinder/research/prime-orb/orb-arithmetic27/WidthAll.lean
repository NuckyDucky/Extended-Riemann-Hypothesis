import WidthBoard

/-! ## Preserving all projections from the initial word

Adapts the Prime Orb word and carry proofs and OpenAI math DigitSum
(revision 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0).
-/
noncomputable section
namespace OrbArithmetic.Spectrum
open OrbArithmetic.Thin OrbArithmetic.Radix
open scoped Classical
open FieldTarget Filter NumberField Real
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes DigitSum Resonance Birth
open OAI.NumberTheory.Transcendence.Tensor (Plane)
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
set_option linter.concreteInstances false
open FieldTarget.WordTrial (rate rate_lower)
open FieldTarget.AxisLedger (carryOverhead Extended liftPart)

variable (p : Plan) (slots : ℕ)
variable {K : Type} [Field K] [NumberField K] {sa : ScaleParams}

open Activation Activation.Extraction
variable {n : ℕ}

def debt {k X : Type} [Field k] (J : ColdPrice k) (r : ReadFrame)
    (f : (Fin n → Word p) → X) : ℝ :=
  (rate r + width r.anchors) * (n * (p.bits*log 2)) - J.center (board r.anchors f)

def display {E ι X : Type} [Finite E] [Fintype ι] {Q : DigitPrime K}
    (m : ℕ) (V : View Plane E) (a : ι → Low Q E) (y : Fin n → E → 𝓞 K)
    (f : (Fin n → Word p) → X) :=
  V.withLows a ⊔ View.copy finalSite (f ∘ tuple p slots Q m y)

lemma debt_id {k : Type} [Field k] (J : ColdPrice k) (r : ReadFrame) (n : ℕ) :
    debt p J r (id : (Fin n → Word p) → _) = 0 := by
  rw [debt,arbitrary J.toPrice _ _ Function.injective_id,← delta,sub_add_cancel,
    log_card_vec]
  norm_num

lemma display_id {E ι : Type} [Finite E] [Fintype ι] {Q : DigitPrime K}
    (m : ℕ) (V : View Plane E) (a : ι → Low Q E) (y : Fin n → E → 𝓞 K) :
    display p slots m V a y id = V.withFinal a (codes p slots Q m y) := by
  ext u x z
  simp only [display,View.withFinal,View.rel_sup, View.rel_copy, Function.comp_apply,
    id_eq,funext_iff,tuple,codes,Nat.cast_inj,(ZMod.val_injective _).eq_iff]

section
variable {Q : DigitPrime K}
structure Ticket (s : Scale Q.q sa) (H : ColdPrice K) (J : ColdPrice (ZMod Q.q))
    (D : ℕ) (r : ReadFrame) (j : ℕ)
    {E : Type} [Finite E] (V : View Plane E) {ι : Type} [Fintype ι] (lows : ι → Low Q E)
    {n : ℕ} (y w : Fin n → E → 𝓞 K) : Prop where
  rich : complete p slots Q s.m y
  low : LowOK V n lows
    ((j : ℝ) * ((s.m : ℝ) * (s.b : ℝ) ^ 10))
    ((j : ℝ) * (s.m : ℝ) ^ D)
  has (i) (u) (hu : u ∈ r.anchors) : V.Has u (y i)
  output (i e) : WidthLE (y i e) (limit slots Q s.m)
  width (i e) : WidthLE (w i e) (widthAt p Q s j)
  tag {k : Type} [Field k] {A : SpectralAlgebra k s.m}
      (t : TagTest Q s A E) (good : t.Good V lows)
      (i : Fin n) (P : Plane) (hP : P ∈ aperturePlus) (hs : P 0 = 1) :
    A.Pass s.m (t.eval (w i - y i)) (Momentum.of P)
  price {X : Type} (f : (Fin n → Word p) → X) :
    n * wordQuota p r Q s D j - debt p J r f ≤
      J.center (display p slots s.m V lows y f) - H.center V - charge lows +
      J.readCost (display p slots s.m V lows y f) (residue Q j w) r.F

lemma Ticket.forget {s : Scale Q.q sa} {H : ColdPrice K} {J : ColdPrice (ZMod Q.q)}
    {D j : ℕ} {r : ReadFrame} {E : Type} [Finite E] {V : View Plane E}
    {ι : Type} [Fintype ι] {lows : ι → Low Q E} {y w : Fin n → E → 𝓞 K}
    (t : Ticket p slots s H J D r j V lows y w) :
    Radix.Progress p slots s H J D r j V lows y w := by
  refine ⟨t.rich,t.low,t.has,t.output,t.width,t.tag,?_⟩
  simpa only [display_id,debt_id,sub_zero] using t.price id

variable (Q)

/-- Progress to depth `j`, at fixed lane count. -/
def Access (s : Scale Q.q sa) (H : ColdPrice K) (J : ColdPrice (ZMod Q.q))
    (D : ℕ) (r : ReadFrame) (n j : ℕ) : Prop :=
  ∃ (E : Type) (_ : Finite E) (_ : Nonempty E) (ι : Type) (_ : Fintype ι)
    (V : View Plane E) (lows : ι → Low Q E)
    (y w : Fin n → E → 𝓞 K), Ticket p slots s H J D r j V lows y w
end

open private Label diag emptyLows rel_diag price_diag from OrbThinWord
open private output red_output decode_output output_width from WidthRadix

section
variable (Q : DigitPrime K) (m : ℕ) {n : ℕ}
variable (a : Finset Plane)
private lemma initial_display (cap : 2^p.bits ≤ Q.q^slots)
    {X : Type} (f : (Fin n → Word p) → X) :
    display p slots m (diag p Q m n a a) (emptyLows p Q m n) (output p slots Q m) f =
      (View.copies a id).prod (board a f) := by
  have h : tuple p slots Q m (output (n := n) p slots Q m) = Prod.snd :=
    funext fun x => funext fun j => decode_output p slots Q m cap x j
  rw [display,h]
  ext u x y
  simp only [View.rel_sup,View.rel_withLows,rel_diag,IsEmpty.forall_iff,
    and_true,View.rel_copy,Function.comp_apply, View.rel_prod,board,View.rel_copies,
    id_eq,and_assoc]

private lemma read_prefix {k : Type} [Field k] (G : ColdPrice k) [FiniteRead] (f : Profile)
    (W : View Plane (Fin n → Word p)) :
    G.readCost ((View.copies a id).prod W) (residue Q m (output p slots Q m)) f =
      n * (m * log Q.q) * ((f ⊔ Profile.span a).mass - (Profile.span a).mass) := by
  have e : residue (n := n) Q m (output p slots Q m) = id ∘ Prod.fst :=
    funext fun _ => funext fun _ => red_output ..
  rw [e, G.readCost_prod_fst, G.readCost_diag, log_card_vec]
end

variable {Q : DigitPrime K} {s : Scale Q.q sa} {H : ColdPrice K} {J : ColdPrice (ZMod Q.q)}
variable {D : ℕ} {r : ReadFrame}

theorem start_all {n : ℕ} [FiniteRead] (cap : 2^p.bits ≤ Q.q^slots)
    (fit : limit slots Q s.m ≤ widthAt p Q s s.m) (hr : r.Good) :
    Access p slots Q s H J D r n s.m := by
  refine ⟨Label p Q s.m n, inferInstance, inferInstance, Empty, inferInstance,
    diag p Q s.m n r.anchors r.anchors, emptyLows p Q s.m n, output p slots Q s.m, output p slots Q s.m, {
      rich := fun v => ⟨(0,v), fun i => decode_output p slots Q _ cap _ _⟩
      low := ?_
      has i u hu := fun x y h => congrArg _ (Prod.ext (((rel_diag ..).mp h).1 hu)
                                                   (((rel_diag ..).mp h).2 hu))
      output := output_width p slots Q s.m
      width i e := (output_width p slots Q s.m i e).mono fit
      tag _ _ _ _ _ _ := by simp
      price := ?_
    }⟩
  · constructor
    · exact fun i => i.elim
    · rw [Fintype.sum_empty]; positivity
    · rw [Fintype.card_empty, Nat.cast_zero]; positivity
    all_goals exact fun i => i.elim
  intro X f
  rw [initial_display _ _ _ _ _ cap,J.center_prod,J.center_copies_width,
    log_card_vec,price_diag,read_prefix,charge,Fintype.sum_empty,sub_zero]
  have block := hr.integral
  unfold wordQuota debt width
  have := log_q_pos Q
  have lt : 0 < log 2 := log_pos (by norm_num)
  have loss := mul_nonneg (credit_nonneg s.m_le_N) (penalty_nonneg Q D)
  linear_combination (n : ℝ) * s.m * log Q.q * block +
    (n : ℝ) * loss

#print axioms debt_id
#print axioms display_id
#print axioms Ticket.forget
#print axioms start_all
end OrbArithmetic.Spectrum
