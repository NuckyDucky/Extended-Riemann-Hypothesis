import WidthChoose
import WidthClose

/-! ## An arithmetic sample with simultaneous guarantees for every observation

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

variable {K : Type} [Field K] [NumberField K] {sa : ScaleParams}

attribute [local instance] readKnowledge
variable {Q : DigitPrime K} {H : ColdPrice K} {J : ColdPrice (ZMod Q.q)}
variable {s : Scale Q.q sa}
open Activation Activation.Extraction
open OrbArithmetic.Cylinders

structure Full (Q : DigitPrime K) (s : Scale Q.q sa) (H : ColdPrice K)
    (J : ColdPrice (ZMod Q.q)) (C slots bits : ℕ) (loss : ℝ) (n : ℕ)
    {E ι : Type} [Finite E] [Fintype ι] (V : View Plane E)
    (a : ι → Low Q E) (y : Fin n → E → 𝓞 K) : Prop where
  sample : Sample Q s H J C slots bits loss n V a y
  all : ∃ r : ReadFrame, r.Good ∧
    ∀ {X : Type} (f : Words bits n → X),
      rate r * bits * log 2 - loss - debt (fixed bits 0 le_rfl) J r f / n ≤
        seen Q s.m slots bits H J V a y f

/-- Both lengths and the eventual width constant can be chosen after the lane count. -/
def Market (Q : DigitPrime K) (s : Scale Q.q sa) (H : ColdPrice K)
    (J : ColdPrice (ZMod Q.q)) (C₀ : ℕ) (loss : ℝ) : Prop :=
  ∃ (n : ℕ) (_ : NeZero n), ∀ C : ℕ, C₀ ≤ C → ∀ slots bits : ℕ,
    overhead Q slots ≤ s.m * Q.c → overhead Q slots ≤ C * √(log s.m) →
    2^bits ≤ Q.q^slots →
    ∃ (E : Type) (_ : Finite E) (_ : Nonempty E) (ι : Type) (_ : Fintype ι)
      (V : View Plane E) (a : ι → Low Q E) (y : Fin n → E → 𝓞 K),
      Full Q s H J C slots bits loss n V a y

theorem hold_all (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (sa : ScaleParams)
    (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)) :
    ∃ (C₀ : ℕ) (loss : ℝ), ∀ᶠ s in Scale.large Q.q sa, Market Q s H J C₀ loss := by
  obtain ⟨I,M,hm,h⟩ := all_words Q hq sa H J
  refine ⟨I+3,err (fixed 0 M hm) Q I,?_⟩
  filter_upwards [h] with s hs
  obtain ⟨r,hr,bound⟩ := common_frame Q I s
  obtain ⟨n,hn,lane⟩ := hs r hr
  refine ⟨n,hn,fun C hc slots bits hslot hfit hqbits => ?_⟩
  let p := fixed bits M hm
  obtain ⟨E,_,_,ι,_,V,a,y,w,prog⟩ := lane slots bits hslot hqbits
  have hy : limit slots Q s.m ≤ s.m * Q.c + C * √(log s.m) := by
    rw [limit_eq]; exact add_le_add le_rfl hfit
  obtain ⟨W,adm,narrow,rich,hx,hg⟩ := realize p slots prog hr hc hy (bound p)
  refine ⟨_,inferInstance,inferInstance,ι,inferInstance,W,_,_,⟨adm,?_,rich,r,hr,hx,?_⟩,r,hr,?_⟩
  · rw [← limit_eq]; exact narrow
  · have full := hg id
    rw [debt_id,zero_div,sub_zero] at full
    have eq := exact_gain p slots (Q := Q) (H := H) (J := J) (V := W)
      (m := s.m) (y := fun j => y j ∘ Shares.base) (a := fun i => (a i).comap Shares.base)
      id Function.injective_id
    exact full.trans_eq eq
  · intro X f
    exact hg f

#print axioms hold_all
end OrbArithmetic.Spectrum
