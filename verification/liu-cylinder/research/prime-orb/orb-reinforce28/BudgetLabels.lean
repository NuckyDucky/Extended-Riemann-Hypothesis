import BudgetEnd
import OrbConcrete
import ChannelRange
/-! ## Price the same channel with two accounting rules

Adapted from ChannelLabel. Keep both original half constructions and both
quantifier orders. The gains are asserted for every report on a fixed sample.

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
  {B U : View Plane X} {u v : X → Fin n → ZMod (Q.q^slots)}

open DigitSum
variable {S : Type} [Finite S] [Nonempty S] {r : ReadFrame}

open PrimeOrb.Reserve

def Allows (Q : DigitPrime K) (sa : ScaleParams) (G : ColdPrice K)
    (J : ColdPrice (ZMod Q.q)) (C₀ : ℕ) (loss : Scale Q.q sa → ℝ) : Prop :=
  ∀ᶠ s in Scale.large Q.q sa, ∀ᶠ n : ℕ in atTop,
    0 < n ∧ ∀ C : ℕ, C₀ ≤ C → ∀ slots : ℕ,
    overhead Q slots ≤ s.m * Q.c → overhead Q slots ≤ C * √(log s.m) →
    ∀ (S : Type) [Finite S] [Nonempty S] (w : S → Fin n → ZMod (Q.q^slots)),
      Labels Q s G J C slots n (loss s) w

def oldLoss (Q : DigitPrime K) (p p' : Plan) (I I' : ℕ) :=
  err p Q I + err p' Q I' + cost Q + log Q.q

def newLoss (Q : DigitPrime K) (p p' : Plan) (I I' : ℕ) :=
  durable p Q I + durable p' Q I' + cost Q

def remainder (Q : DigitPrime K) (I I' : ℕ) (s : Scale Q.q sa) :=
  temporary Q s I + temporary Q s I' + startDebit Q s

private lemma card_log (n : ℕ) : 0 ≤ log (n:ℝ) := by
  cases n with
  | zero => simp
  | succ n => exact log_nonneg (by exact_mod_cast Nat.succ_pos n)

theorem actual_saving (hq : 1000000 ≤ Q.q) (p p' : Plan)
    {I I' : ℕ} (hI : 20000600 ≤ I) (hI' : 20000600 ≤ I') :
    newLoss Q p p' I I' + 7 * log Q.q + 16000479999/100 < oldLoss Q p p' I I' ∧
    PrimeOrb.Charge.first Q.q (newLoss Q p p' I I') + 700 + ⌊16000479999 / log Q.q⌋₊ ≤
      PrimeOrb.Charge.first Q.q (oldLoss Q p p' I I') := by
  have nonneg (u : Plan) (i : ℕ) : 0 ≤ durable u Q i :=
    add_nonneg (mul_nonneg (inv_nonneg.mpr (zero_le_one.trans (offset_one Q.q_one_lt)))
      (penalty_nonneg Q i)) (card_log _)
  have fees (u : Plan) : fee u Q ≤ Module.finrank ℚ K * (u.slack + AxisLedger.carryOverhead Q + log 3) :=
    log_card_widthBox_le K (add_nonneg u.nonneg (AxisRadix.allowance_nonneg Q _))
  refine PrimeOrb.Charge.concrete (I:=I) (J:=I') (A:=offset Q.q) (B:=offset Q.q)
    hq (add_nonneg (add_nonneg (nonneg p I) (nonneg p' I')) (card_log _))
    (by exact_mod_cast hI) (by exact_mod_cast hI') le_rfl le_rfl ?_
  unfold oldLoss newLoss durable err penalty
  rw [one_div]
  linear_combination fees p + fees p'

lemma overlap_fine (h : overlap r ≤ (s.N:ℝ)⁻¹) (n : ℕ)
    (bound : overhead Q slots ≤ s.m * Q.c) :
    overlap r * log (Nat.card (Fin n → ZMod (Q.q^slots))) ≤ n * startDebit Q s := by
  have hs : (slots:ℝ) ≤ s.m := by
    apply le_of_mul_le_mul_right _ Q.c_pos
    unfold overhead at bound
    exact (le_add_of_nonneg_right Q.C_pos.le).trans bound
  have hq := log_q_pos Q
  have hn : 0 < (s.N:ℝ) := by exact_mod_cast s.m_pos.trans_le s.m_le_N

  have bound' := (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (slots:ℝ))).trans
    (mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hn.le))
  rw [log_card_vec]
  unfold startDebit
  linear_combination (n:ℝ) * log Q.q * bound'

variable {I I' : ℕ} {M M' : ℝ} {hm : 0 ≤ M} {hm' : 0 ≤ M'}

theorem reference_labels
    (h : Half.Supply Q sa G J I M hm)
    (h' : Half.Supply Q sa (mirror G) (mirror J) I' M' hm') :
    Allows Q sa G J (max I I'+4) (fun _ => oldLoss Q (fixed 0 M hm) (fixed 0 M' hm') I I') := by
  filter_upwards [h,h'] with s hs hs'
  obtain ⟨r,hr,thin⟩ := narrow_frame s
  filter_upwards [hs r hr,hs' r hr] with n one two
  refine ⟨one.1,fun C hc slots hslot fit S _ _ w => ?_⟩
  let A := Fin n → ZMod (Q.q^slots)
  have held : ∀ t ∈ r.anchors, (coupled r w).Has t Prod.snd :=
    fun _ ht _ _ rel => rel.1 ht
  obtain ⟨E,_,_,ι,_,V,a,y,f,first⟩ :=
    realize (by omega : I+4 ≤ C) hr fit hslot one.2 (coupled r w) Prod.snd held
  have held' : ∀ t ∈ r.anchors, (V.map reflY).Has t (other w ∘ f) := by
    intro t ht
    have haveV : V.Has (reflY t) (other w ∘ f) :=
      fun _ _ rel => (first.base rel).2 (Finset.mem_image_of_mem reflY ht)
    simpa only [reflY_reflY] using Sectors.reflect_has haveV
  obtain ⟨F,_,_,κ,_,W,b,z,g,second⟩ :=
    realize (by omega : I'+4 ≤ C) hr fit hslot two.2 (V.map reflY)
      (other w ∘ f) held'
  have pair := stack_result (v:=other w) first second.turn
  obtain ⟨T,o,adm,hw,hseen,hprice⟩ := pair.finish fit
  refine ⟨F,inferInstance,inferInstance,_,inferInstance,T,_,o,Prod.fst ∘ (f ∘ g),adm,hw,?_,?_,?_⟩
  · intro i e
    rw [hseen]
    simp only [Function.comp_apply,other,Pi.sub_apply,add_sub_cancel]
  · exact Function.Surjective.comp (fun x => ⟨(x,0),rfl⟩) pair.onto
  intro X report
  have pos : 0 < (n:ℝ) := by exact_mod_cast one.1
  rw [jointGain,le_div_iff₀ pos,sub_mul,div_mul_eq_mul_div,div_mul_cancel₀ _ pos.ne']
  have start := initial G J hr w report
  have e := overlap_cost thin n hslot
  have paid := hprice (View.copy finalSite (report ∘ (Prod.fst : S × A → S)))
  rw [View.comap_copy,Function.comp_assoc] at paid
  unfold oldLoss
  linear_combination start + e + paid


theorem repriced_labels
    (h : Half.BudgetSupply Q sa G J I M hm)
    (h' : Half.BudgetSupply Q sa (mirror G) (mirror J) I' M' hm') :
    Allows Q sa G J (max I I'+4)
      (fun s => newLoss Q (fixed 0 M hm) (fixed 0 M' hm') I I' + remainder Q I I' s) := by
  filter_upwards [h,h'] with s hs hs'
  obtain ⟨r,hr,thin⟩ := narrow_frame s
  filter_upwards [hs r hr,hs' r hr] with n one two
  refine ⟨one.1,fun C hc slots hslot fit S _ _ w => ?_⟩
  let A := Fin n → ZMod (Q.q^slots)
  have held : ∀ t ∈ r.anchors, (coupled r w).Has t Prod.snd :=
    fun _ ht _ _ rel => rel.1 ht
  obtain ⟨E,_,_,ι,_,V,a,y,f,first⟩ :=
    budget_realize (by omega : I+4 ≤ C) hr fit hslot one.2 (coupled r w) Prod.snd held
  have held' : ∀ t ∈ r.anchors, (V.map reflY).Has t (other w ∘ f) := by
    intro t ht
    have haveV : V.Has (reflY t) (other w ∘ f) :=
      fun _ _ rel => (first.base rel).2 (Finset.mem_image_of_mem reflY ht)
    simpa only [reflY_reflY] using Sectors.reflect_has haveV
  obtain ⟨F,_,_,κ,_,W,b,z,g,second⟩ :=
    budget_realize (by omega : I'+4 ≤ C) hr fit hslot two.2 (V.map reflY)
      (other w ∘ f) held'
  have pair := stack_result (v:=other w) first second.turn
  obtain ⟨T,o,adm,hw,hseen,hprice⟩ := pair.finish fit
  refine ⟨F,inferInstance,inferInstance,_,inferInstance,T,_,o,Prod.fst ∘ (f ∘ g),adm,hw,?_,?_,?_⟩
  · intro i e
    rw [hseen]
    simp only [Function.comp_apply,other,Pi.sub_apply,add_sub_cancel]
  · exact Function.Surjective.comp (fun x => ⟨(x,0),rfl⟩) pair.onto
  intro X report
  have pos : 0 < (n:ℝ) := by exact_mod_cast one.1
  rw [jointGain,le_div_iff₀ pos,sub_mul,div_mul_eq_mul_div,div_mul_cancel₀ _ pos.ne']
  have start := initial G J hr w report
  have e := overlap_fine thin n hslot
  have paid := hprice (View.copy finalSite (report ∘ (Prod.fst : S × A → S)))
  rw [View.comap_copy,Function.comp_assoc] at paid
  unfold newLoss remainder
  linear_combination start + e + paid


/-- Both sides use the same thresholds and digit suppliers. The improvement
is over this explicit earlier certificate. Arbitrary losses
in the earlier existential conclusion are never compared. -/
theorem paired_labels (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (sa : ScaleParams)
    (G : ColdPrice K) (J : ColdPrice (ZMod Q.q)) :
    ∃ (C₀ I I' : ℕ) (M L : ℝ),
      L + 7 * log Q.q + 16000479999/100 < M ∧
      PrimeOrb.Charge.first Q.q L + 700 + ⌊16000479999 / log Q.q⌋₊ ≤ PrimeOrb.Charge.first Q.q M ∧
      Allows Q sa G J C₀ (fun _ => M) ∧ Allows Q sa G J C₀ (fun s => L + remainder Q I I' s) := by
  obtain ⟨I,W,hw,hI,h⟩ := Half.budget_supply Q hq sa G J
  obtain ⟨I',W',hw',hI',h'⟩ := Half.budget_supply Q hq sa (mirror G) (mirror J)
  have saving := actual_saving hq (fixed 0 W hw) (fixed 0 W' hw') hI hI'
  exact ⟨_,I,I',_,_,saving.1,saving.2,reference_labels h.original h'.original,repriced_labels h h'⟩

#print axioms actual_saving
#print axioms overlap_fine
#print axioms reference_labels
#print axioms repriced_labels
#print axioms paired_labels
end OrbArithmetic.Channel
