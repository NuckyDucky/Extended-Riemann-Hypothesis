import ChannelFinish

/-! ## Prescribed labels at constant loss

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
lemma overlap_cost (h : overlap r ≤ (s.N:ℝ)⁻¹) (n : ℕ)
    (bound : overhead Q slots ≤ s.m * Q.c) :
    overlap r * log (Nat.card (Fin n → ZMod (Q.q^slots))) ≤ n * log Q.q := by
  have hs : (slots:ℝ) ≤ s.m := by
    apply le_of_mul_le_mul_right _ Q.c_pos
    unfold overhead at bound
    exact (le_add_of_nonneg_right Q.C_pos.le).trans bound
  have hq := log_q_pos Q
  have hn : 0 < (s.N:ℝ) := by exact_mod_cast s.m_pos.trans_le s.m_le_N
  have cost : overlap r * (slots:ℝ) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (slots:ℝ))).trans ?_
    rw [inv_mul_le_iff₀ hn,mul_one]
    exact hs.trans (by exact_mod_cast s.m_le_N)
  rw [log_card_vec]
  linear_combination (n:ℝ) * log Q.q * cost

def Labels (Q : DigitPrime K) (s : Scale Q.q sa) (G : ColdPrice K) (J : ColdPrice (ZMod Q.q))
    (C slots n : ℕ) (loss : ℝ) (w : S → Fin n → ZMod (Q.q^slots)) : Prop :=
  ∃ (E : Type) (_ : Finite E) (_ : Nonempty E) (ι : Type) (_ : Fintype ι)
    (V : View Plane E) (a : ι → Low Q E) (y : Fin n → E → 𝓞 K) (ans : E → S),
    Admissible Q s C V a y ∧ (∀ i e, WidthLE (y i e) (limit slots Q s.m)) ∧
    (∀ i e, high Q s.m slots (y i e) = w (ans e) i) ∧
    Function.Surjective ans ∧ ∀ (X : Type) (f : S → X),
      log (Nat.card (Set.range f)) / n / 100 - loss ≤ jointGain G J V a n (f ∘ ans)

theorem labels (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (sa : ScaleParams)
    (G : ColdPrice K) (J : ColdPrice (ZMod Q.q)) :
    ∃ (C₀ : ℕ) (loss : ℝ), ∀ᶠ s in Scale.large Q.q sa, ∀ᶠ n : ℕ in atTop,
    0 < n ∧ ∀ C : ℕ, C₀ ≤ C → ∀ slots : ℕ,
    overhead Q slots ≤ s.m * Q.c → overhead Q slots ≤ C * √(log s.m) →
    ∀ (S : Type) [Finite S] [Nonempty S] (w : S → Fin n → ZMod (Q.q^slots)), Labels Q s G J C slots n loss w := by
  obtain ⟨I,M,hm,h⟩ := Half.supply Q hq sa G J
  obtain ⟨I',M',hm',h'⟩ := Half.supply Q hq sa (mirror G) (mirror J)
  refine ⟨max I I'+4,err (fixed 0 M hm) Q I + err (fixed 0 M' hm') Q I' + cost Q + log Q.q,?_⟩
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
  linear_combination start + e + paid

#print axioms overlap_cost
#print axioms labels
end OrbArithmetic.Channel
