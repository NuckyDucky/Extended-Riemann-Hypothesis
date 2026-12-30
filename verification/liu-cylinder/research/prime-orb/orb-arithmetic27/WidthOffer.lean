import WidthUniform
import WidthCarry
import WidthObservation

/-! ## A single late scale works for every admissible pair of lengths

Adapts the Prime Orb word and carry proofs and OpenAI math DigitSum
(revision 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0).
-/
noncomputable section
namespace OrbArithmetic.Radix
open OrbArithmetic.Thin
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

lemma common_frame (Q : DigitPrime K) (I : ℕ) (s : Scale Q.q sa) :
    ∃ r : ReadFrame, r.Good ∧ ∀ U : Plan,
    floorPrice U Q I r + fee U Q + s.N * log Q.q * r.F.mass ≤ wordQuota U r Q s I s.N := by
  have hq := log_q_pos Q
  have hN : (0:ℝ) < s.N := by exact_mod_cast s.m_pos.trans_le s.m_le_N
  obtain ⟨r,hr,h⟩ := ReadFrame.exists_good (one_div_pos.mpr hN)
  refine ⟨r,hr,fun U => ?_⟩
  rw [← sub_le_iff_le_add',le_div_iff₀ hN] at h
  have hc : fee U Q ≤ Module.finrank ℚ K * (U.slack + carryOverhead Q + log 3) :=
    log_card_widthBox_le K (add_nonneg U.nonneg (AxisRadix.allowance_nonneg Q _))
  rw [wordQuota,credit_end]
  unfold floorPrice err
  linear_combination log Q.q * h + hc

structure Sample (Q : DigitPrime K) (s : Scale Q.q sa) (H : ColdPrice K)
    (J : ColdPrice (ZMod Q.q)) (C slots bits : ℕ) (loss : ℝ) (n : ℕ)
    {E ι : Type} [Finite E] [Fintype ι] (V : View Plane E)
    (a : ι → Low Q E) (y : Fin n → E → 𝓞 K) : Prop where
  adm : Admissible Q s C V a y
  narrow : ∀ j l, WidthLE (y j l) (s.m * Q.c + overhead Q slots)
  rich : complete (fixed bits 0 le_rfl) slots Q s.m y
  price : ∃ r : ReadFrame, r.Good ∧ (∀ j u, u ∈ r.anchors → V.center.Has u (y j)) ∧
    rate r * bits * log 2 - loss ≤ gain H J V a (codes (fixed bits 0 le_rfl) slots Q s.m y)

/-- Both lengths and the eventual width constant can be chosen after the lane count. -/
def Offered (Q : DigitPrime K) (s : Scale Q.q sa) (H : ColdPrice K)
    (J : ColdPrice (ZMod Q.q)) (C₀ : ℕ) (loss : ℝ) : Prop :=
  ∃ (n : ℕ) (_ : NeZero n), ∀ C : ℕ, C₀ ≤ C → ∀ slots bits : ℕ,
    overhead Q slots ≤ s.m * Q.c → overhead Q slots ≤ C * √(log s.m) →
    2^bits ≤ Q.q^slots →
    ∃ (E : Type) (_ : Finite E) (_ : Nonempty E) (ι : Type) (_ : Fintype ι)
      (V : View Plane E) (a : ι → Low Q E) (y : Fin n → E → 𝓞 K),
      Sample Q s H J C slots bits loss n V a y

theorem offer (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (sa : ScaleParams)
    (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)) :
    ∃ (C₀ : ℕ) (loss : ℝ), ∀ᶠ s in Scale.large Q.q sa, Offered Q s H J C₀ loss := by
  obtain ⟨I,M,hm,h⟩ := uniform Q hq sa H J
  refine ⟨I+3,err (fixed 0 M hm) Q I,?_⟩
  filter_upwards [h] with s hs
  obtain ⟨r,hr,bound⟩ := common_frame Q I s
  obtain ⟨n,hn,lane⟩ := hs r hr
  refine ⟨n,hn,fun C hc slots bits hslot hfit hqbits => ?_⟩
  let p := fixed bits M hm
  obtain ⟨E,_,_,ι,_,V,a,y,w,prog⟩ := lane slots bits hslot hqbits
  have hy : limit slots Q s.m ≤ s.m * Q.c + C * √(log s.m) := by
    rw [limit_eq]; exact add_le_add le_rfl hfit
  have block := of_progress p slots prog hr hc hy (bound p)
  obtain ⟨W,adm,narrow,rich,hx,hg⟩ := Last.realize p slots block (r := r) prog.has
  refine ⟨_,inferInstance,inferInstance,ι,inferInstance,W,_,_,adm,?_,rich,r,hr,hx,hg⟩
  rw [← limit_eq]
  exact narrow

#print axioms common_frame
#print axioms offer
end OrbArithmetic.Radix
