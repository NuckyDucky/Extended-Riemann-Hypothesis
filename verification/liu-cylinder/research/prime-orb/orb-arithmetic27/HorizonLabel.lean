import HorizonSupply
import ChannelBinary

/-! ## One variable-scale example before every deterministic report

Uses the OpenAI math plane and price API, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
noncomputable section
namespace OrbArithmetic.Horizon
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
open OrbArithmetic.Sectors (tops)
theorem labels (Q : DigitPrime K) (hq : 1000000 ≤ Q.q)
    (G : ColdPrice K) (J : ColdPrice (ZMod Q.q)) :
    ∃ (C₀ : ℕ) (loss : ℝ), ∀ᶠ z in Varying.horizon Q.q, let s := z.2
     ∀ᶠ n : ℕ in atTop,
    0 < n ∧ ∀ C : ℕ, C₀ ≤ C → ∀ slots : ℕ,
    overhead Q slots ≤ s.m * Q.c → overhead Q slots ≤ C * √(log s.m) →
    ∀ (S : Type) [Finite S] [Nonempty S] (w : S → Fin n → ZMod (Q.q^slots)), Labels Q s G J C slots n loss w := by
  obtain ⟨I,M,hm,h⟩ := Horizon.supply Q hq G J
  obtain ⟨I',M',hm',h'⟩ := Horizon.supply Q hq (mirror G) (mirror J)
  refine ⟨max I I'+4,err (fixed 0 M hm) Q I + err (fixed 0 M' hm') Q I' + cost Q + log Q.q,?_⟩
  filter_upwards [h,h'] with z hs hs' s
  obtain ⟨r,hr,thin⟩ := narrow_frame s
  filter_upwards [hs r hr,hs' r hr] with n one two
  refine ⟨one.1,fun C hc slots hslot fit S _ _ w => ?_⟩
  let A := Fin n → ZMod (Q.q^slots)
  have held : ∀ t ∈ r.anchors, (coupled r w).Has t Prod.snd :=
    fun _ ht _ _ rel => rel.1 ht
  obtain ⟨E,_,_,ι,_,V,a,y,f,first⟩ :=
    Channel.realize (by omega : I+4 ≤ C) hr fit hslot one.2 (coupled r w) Prod.snd held
  have held' : ∀ t ∈ r.anchors, (V.map reflY).Has t (other w ∘ f) := by
    intro t ht
    have haveV : V.Has (reflY t) (other w ∘ f) :=
      fun _ _ rel => (first.base rel).2 (Finset.mem_image_of_mem reflY ht)
    simpa only [reflY_reflY] using Sectors.reflect_has haveV
  obtain ⟨F,_,_,κ,_,W,b,z,g,second⟩ :=
    Channel.realize (by omega : I'+4 ≤ C) hr fit hslot two.2 (V.map reflY)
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

theorem lower (Q : DigitPrime K) (hq : 1000000 ≤ Q.q)
    (G : ColdPrice K) (J : ColdPrice (ZMod Q.q)) :
    ∃ (C₀ : ℕ) (loss : ℝ), ∀ᶠ z in Varying.horizon Q.q, let s := z.2
     ∀ᶠ n : ℕ in atTop,
    0 < n ∧ ∀ C : ℕ, C₀ ≤ C → ∀ slots : ℕ, overhead Q slots ≤ s.m * Q.c → overhead Q slots ≤ C * √(log s.m) →
      ∃ (E : Type) (_ : Finite E) (_ : Nonempty E) (ι : Type) (_ : Fintype ι)
        (V : View Plane E) (a : ι → Low Q E) (y : Fin n → E → 𝓞 K),
        Universal Q s G J C slots loss V a y := by
  obtain ⟨C₀,L,h⟩ := labels Q hq G J
  refine ⟨C₀,L,?_⟩
  filter_upwards [h] with z hs s
  filter_upwards [hs] with n hn
  refine ⟨hn.1,fun C hc slots room fit => ?_⟩
  obtain ⟨E,_,_,ι,_,V,a,y,ans,adm,small,hval,onto,lo⟩ :=
    hn.2 C hc slots room fit _ id
  have eq : tops Q s.m slots y = ans := funext fun e => funext fun i => hval i e
  subst ans
  exact ⟨E,inferInstance,inferInstance,ι,inferInstance,V,a,y,adm,small,onto,lo⟩

#print axioms labels
#print axioms lower
end OrbArithmetic.Horizon
