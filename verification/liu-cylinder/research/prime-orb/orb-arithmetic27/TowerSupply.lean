import TowerPayer

/-! ## One cheap source and a full terminal set of digits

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

open OrbArithmetic.Half (Frame)
open Resonance.Spread
attribute [local instance] readKnowledge

def Supply (Q : DigitPrime K) (H : ColdPrice K)
    (J : ColdPrice (ZMod Q.q)) (I : ℕ) (M : ℝ) (hm : 0 ≤ M) : Prop :=
  ∀ᶠ z in Varying.horizon Q.q, let s := z.2
    ∀ r : ReadFrame, Frame s r → ∀ᶠ n : ℕ in atTop,
    0 < n ∧ Payer Q H J I (fixed 0 M hm) (source s) r.F n (unitCost Q s) ∧
      ∀ d : Digit s, Payer Q H J I (fixed 0 M hm) d r.F n (standard s)

theorem supply (Q : DigitPrime K) (hq : 1000000 ≤ Q.q)
    (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)) :
    ∃ (D : ℕ) (M : ℝ) (hm : 0 ≤ M), Supply Q H J D M hm := by
  have reads : FiniteRead := finiteRead
  have masks : Mask.Law := Mask.law
  have hc : Spread.Construction := Spread.construct AxisReflection.splitting
  have hs : Spread.PulseSaturation := Spread.pulseSaturation Spread.probePropagation
    Spread.depthTransfer Probes.rulebook
  obtain ⟨I,M,hm,h⟩ := Horizon.supply Q hq H J
  refine ⟨max I exponent,M,hm,?_⟩
  filter_upwards [h,Horizon.realize Q hc hq,Varying.low_width Q exponent]
    with z orig avail low s r hframe
  let d := source s
  have hl : d.low := early s
  obtain ⟨p,t,hp⟩ := avail d
  filter_upwards [orig r hframe,
    Spread.Realization.success H J WingMirror.mirror hs t.secant] with n hn hborn
  refine ⟨hn.1,?_,fun i => ?_⟩
  · obtain ⟨w⟩ := hp n
    obtain ⟨hb,hr⟩ := hborn w (Spread.Entry.destinations p)
    have hf := hframe.window
    have digit := w.fullDigit Spread.lowPropagation t hl hf hb
      (hr t.τ d.τ_le_one (hf.serves p (t.B_low hl).le))
    refine realized w (t.k_low hl) ?_ (digit.mono (le_max_right I exponent))
    unfold widthAt
    apply OrbitFits.advance d.lt
    change _ ≤ (s.N:ℝ)*Q.c + M
    linarith only [low d hl,hm]
  · obtain ⟨pr,w,fit,E,_,_,ι,_,V,a,o,z,hz⟩ := hn.2 i
    exact regular ⟨pr,w,fit,E,inferInstance,inferInstance,ι,inferInstance,V,a,o,z,
      hz.mono (le_max_left I exponent)⟩

#print axioms supply
end OrbArithmetic.Tower
