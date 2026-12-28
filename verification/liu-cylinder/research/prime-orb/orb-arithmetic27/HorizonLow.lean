import WingLows
import ArcLow

/-! ## Low digits with variable scale parameters and the half-angle estimate

Uses the Prime Orb arithmetic library and OpenAI math revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
noncomputable section
namespace OrbArithmetic.Horizon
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

open OrbArithmetic.Half
lemma realize (Q : DigitPrime K) (hc : Spread.Construction) (hq : 10 ^ 6 ≤ Q.q) :
    ∀ᶠ z in Varying.horizon Q.q, ∀ d : Digit z.2,
      ∃ p : Params Q.q, Tuned Q p d ∧ ∀ n, Nonempty (Spread.Realization Q p n) := by
  obtain ⟨b, hb⟩ := hc K
  filter_upwards [Varying.tuned Q hq b] with z hs d
  obtain ⟨p, hp, hpb⟩ := hs d
  refine ⟨p, hp, fun n ↦ ?_⟩
  have hn : Spread.Narrow (Initial.input (n := n) Q) (Real.log p.B) :=
    fun l e ↦ ⟨(Initial.width_fst Q l e).mono hp.input, (Initial.width_snd Q l e).mono hp.input⟩
  obtain ⟨T, f, born, setup, ctrl, input, fork, final, narrow, h₁, h₂⟩ :=
    hb p hpb (Spread.Entry.start p n) Initial.ctrl (Initial.input Q)
      (Spread.Entry.holds_ctrl p n) (Spread.Entry.held_input n Q p) hn
  exact ⟨⟨T, f, born, setup, ctrl, input, fork, final, narrow, h₁, h₂⟩⟩

def Lows (Q : DigitPrime K) (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)) : Prop :=
  ∃ C : ℕ, ∀ᶠ z in Varying.horizon Q.q, let s := z.2
    ∀ (d : Digit s) (F : Profile), d.low → Window s F →
    ∀ᶠ n in atTop, ∃ (E : Type) (_ : Finite E) (_ : Nonempty E) (ι : Type) (_ : Fintype ι)
      (V : View Plane E) (l : ι → Low Q E) (o z : Fin n → E → 𝓞 K),
      OrbArithmetic.Half.Flex Q H J C d (ordinary d) (d.j * Q.c + s.m * Real.log d.R ^ C) F V l o z

theorem lows (hm : Reflection.Wing.Bound) (hc : Spread.Construction)
    (lowProp : Spread.LowPropagation) (hs : Spread.PulseSaturation)
    (Q : DigitPrime K) (hq : 10 ^ 6 ≤ Q.q)
    (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)) :
    Lows Q H J := by
  refine ⟨exponent, ?_⟩
  filter_upwards [realize Q hc hq] with z h₀ s d F hl hf
  obtain ⟨p, h, hp⟩ := h₀ d
  filter_upwards [Spread.Realization.success H J hm hs h.secant] with n hn
  obtain ⟨r⟩ := hp n
  obtain ⟨hb,hr⟩ := hn r (Spread.Entry.destinations p)
  refine ⟨r.T.E, inferInstance, inferInstance, Fin n, inferInstance, _, _, _, _,
      r.fullDigit lowProp h hl hf hb (hr h.τ d.τ_le_one ?_)⟩
  exact hf.serves p (h.B_low hl).le

#print axioms realize
#print axioms lows
end OrbArithmetic.Horizon
