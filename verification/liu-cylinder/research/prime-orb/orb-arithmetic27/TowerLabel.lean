import TowerRealize
import TowerDepth
import TowerFrame
import SpanLaw

/-! ## All postprocessing tests at the same extended depth

Uses the OpenAI math plane and price API, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
noncomputable section
namespace OrbArithmetic.Tower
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
variable {S : Type} [Finite S] [Nonempty S] {r : ReadFrame}
lemma overlap_bound {Δ : ℕ} (h : overlap r ≤ ((s.N+Δ:ℕ):ℝ)⁻¹) (n : ℕ)
    (bound : overhead Q slots ≤ available Q s Δ) :
    overlap r * log (Nat.card (Fin n → ZMod (Q.q^slots))) ≤ n * log Q.q := by
  have hs : (slots:ℝ) ≤ ((s.N+Δ:ℕ):ℝ) := by
    apply le_of_mul_le_mul_right _ Q.c_pos
    unfold overhead available at bound
    refine (le_add_of_nonneg_right Q.C_pos.le).trans (bound.trans ?_)
    exact mul_le_mul_of_nonneg_right (sub_le_self _ (Nat.cast_nonneg _)) Q.c_pos.le
  have hq := log_q_pos Q
  have hn : 0 < ((s.N+Δ:ℕ):ℝ) := by exact_mod_cast (s.m_pos.trans_le s.m_le_N).trans_le (Nat.le_add_right _ Δ)
  have cost : overlap r * (slots:ℝ) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (slots:ℝ))).trans ?_
    rw [inv_mul_le_iff₀ hn,mul_one]
    exact hs
  rw [log_card_vec]
  linear_combination (n:ℝ) * log Q.q * cost

theorem labels (Q : DigitPrime K) (hq : 1000000 ≤ Q.q)
    (G : ColdPrice K) (J : ColdPrice (ZMod Q.q)) :
    ∃ (C₀ : ℕ) (loss : ℝ), ∀ᶠ z in Varying.horizon Q.q, let s := z.2
     ∀ᶠ n : ℕ in atTop,
    0 < n ∧ ∀ C : ℕ, C₀ ≤ C → ∀ slots : ℕ,
    overhead Q slots ≤ available Q s (extra Q s) →
    ∀ (S : Type) [Finite S] [Nonempty S] (w : S → Fin n → ZMod (Q.q^slots)), Span.Labels Q s G J C slots n loss w := by
  obtain ⟨I,M,hm,h⟩ := Tower.supply Q hq G J
  obtain ⟨I',M',hm',h'⟩ := Tower.supply Q hq (mirror G) (mirror J)
  refine ⟨max I I'+4,error Q hm I + error Q hm' I' + cost Q + log Q.q,?_⟩
  filter_upwards [h,h'] with z hs hs' s
  obtain ⟨r,hr,thin⟩ := narrow_frame s (extra Q s)
  filter_upwards [hs r hr,hs' r hr] with n one two
  refine ⟨one.1,fun C hc slots hslot S _ _ w => ?_⟩
  obtain ⟨D,ic,fit⟩ := Span.exponent (Q:=Q) s C (overhead Q slots)
  let A := Fin n → ZMod (Q.q^slots)
  have held : ∀ t ∈ r.anchors, (coupled r w).Has t Prod.snd :=
    fun _ ht _ _ rel => rel.1 ht
  obtain ⟨E,_,_,ι,_,V,a,y,f,ha,first⟩ :=
    Tower.realize (by omega : I+4 ≤ C) ic hr fit (paid Q s) hslot one.2.1 one.2.2 (coupled r w) Prod.snd held
  have held' : ∀ t ∈ r.anchors, (V.map reflY).Has t (other w ∘ f) := by
    intro t ht
    have haveV : V.Has (reflY t) (other w ∘ f) :=
      fun _ _ rel => (first.base rel).2 (Finset.mem_image_of_mem reflY ht)
    simpa only [reflY_reflY] using Sectors.reflect_has haveV
  obtain ⟨F,_,_,κ,_,W,b,z,g,hb,second⟩ :=
    Tower.realize (by omega : I'+4 ≤ C) ic hr fit (paid Q s) hslot two.2.1 two.2.2 (V.map reflY)
      (other w ∘ f) held'
  have pair := Span.combine (v:=other w) first second.turn ha (Sectors.low_ok hb)
  obtain ⟨T,o,adm,hw,hseen,hprice⟩ := Span.finish pair
  refine ⟨F,inferInstance,inferInstance,_,inferInstance,T,_,o,Prod.fst ∘ (f ∘ g),adm,hw,?_,?_,?_⟩
  · intro i e
    rw [hseen]
    simp only [Function.comp_apply,other,Pi.sub_apply,add_sub_cancel]
  · exact Function.Surjective.comp (fun x => ⟨(x,0),rfl⟩) pair.onto
  intro X report
  have pos : 0 < (n:ℝ) := by exact_mod_cast one.1
  rw [jointGain,le_div_iff₀ pos,sub_mul,div_mul_eq_mul_div,div_mul_cancel₀ _ pos.ne']
  have start := initial G J hr w report
  have e := overlap_bound thin n hslot
  have paid := hprice (View.copy finalSite (report ∘ (Prod.fst : S × A → S)))
  rw [View.comap_copy,Function.comp_assoc] at paid
  linear_combination start + e + paid

#print axioms overlap_bound
#print axioms labels
end OrbArithmetic.Tower
