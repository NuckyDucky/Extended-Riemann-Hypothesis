import SectorSide
import SectorGain

/-! ## Two independent sectors at the same lane count and width

Uses the OpenAI math plane and price API, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
noncomputable section
namespace OrbArithmetic.Sectors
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
variable {m slots : ℕ} {p : Plan} {D D' : Cell} {r t : ReadFrame}

open OrbArithmetic.Radix
open FieldTarget.WordTrial (rate rate_lower)
attribute [local instance] readKnowledge
variable {G : ColdPrice K} {J : ColdPrice (ZMod Q.q)}
  {I bits : ℕ} {M loss : ℝ} {hm : 0 ≤ M}

def Witness (Q : DigitPrime K) (s : Scale Q.q sa) (G : ColdPrice K)
    (J : ColdPrice (ZMod Q.q)) (C slots n : ℕ) (B price : ℝ) : Prop :=
  ∃ (E : Type) (_ : Finite E) (_ : Nonempty E) (ι : Type) (_ : Fintype ι)
      (V : View Plane E) (a : ι → Low Q E) (y : Fin n → E → 𝓞 K),
    Admissible Q s C V a y ∧
    (∀ j e, WidthLE (y j e) (s.m * Q.c + B)) ∧
    price ≤ jointGain G J V a n (tops Q s.m slots y)

lemma merge [Finite E] [Nonempty E] [Finite F] [Nonempty F] [Fintype ι] [Fintype κ] [NeZero n]
    {loss' : ℝ} (hr : r.Good) (ht : t.Good)
    (one : Side Q s G J C slots bits loss r n V a y)
    (two : Side Q s (mirror G) (mirror J) C slots bits loss' t n W b z)
    (fit : Thin.overhead Q slots + log 2 ≤ C * √(log s.m)) :
    Witness Q s G J C slots n (Thin.overhead Q slots + log 2)
      (2 * slope * (bits * log 2) - (loss + loss' + log 2 / 100)) := by
  have h := add_mirror (m:=s.m) (slots:=slots) (p:=fixed bits 0 le_rfl)
    (a:=a) (b:=b) G J hr ht one.has two.has
  have good : limit slots Q s.m + log 2 ≤ s.m * Q.c + C * √(log s.m) := by
    rw [limit_eq,add_assoc]
    exact add_le_add le_rfl fit
  obtain ⟨adm,narrow⟩ := tag_pair one.adm (mirror_tag two.adm) one.half
    (low_ok two.half) one.bound two.bound good
  refine ⟨_,inferInstance,inferInstance,_,inferInstance,_,_,_,adm,?_,?_⟩
  · rw [← add_assoc,← limit_eq]
    exact narrow
  · have nonneg : 0 ≤ (bits:ℝ) * log 2 := mul_nonneg (by positivity) (log_nonneg (by norm_num))
    have lo : slope ≤ rate r := rate_lower hr
    have hi : slope ≤ rate t := rate_lower ht
    linarith only [one.low,two.low,h,mul_le_mul_of_nonneg_right lo nonneg,
      mul_le_mul_of_nonneg_right hi nonneg]

theorem double_width (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (sa : ScaleParams)
    (G : ColdPrice K) (J : ColdPrice (ZMod Q.q)) :
    ∃ (C₀ : ℕ) (loss : ℝ), ∀ᶠ s in Scale.large Q.q sa, ∀ᶠ n : ℕ in atTop,
    0 < n ∧ ∀ C : ℕ, C₀ ≤ C → ∀ slots bits : ℕ,
    Thin.overhead Q slots ≤ s.m * Q.c → Thin.overhead Q slots + log 2 ≤ C * √(log s.m) →
    2^bits ≤ Q.q^slots →
    Witness Q s G J C slots n (Thin.overhead Q slots + log 2)
      (2 * slope * (bits * log 2) - loss) := by
  obtain ⟨I,M,hm,h⟩ := all_lanes Q hq sa G J
  obtain ⟨I',M',hm',h'⟩ := all_lanes Q hq sa (mirror G) (mirror J)
  refine ⟨max I I'+4,err (fixed 0 M hm) Q I + err (fixed 0 M' hm') Q I' + log 2 / 100,?_⟩
  filter_upwards [h,h'] with s hs hs'
  obtain ⟨r,hr,bound⟩ := common_frame Q I s
  obtain ⟨t,ht,bound'⟩ := common_frame Q I' s
  filter_upwards [hs r hr,hs' t ht] with n one two
  have : NeZero n := ⟨one.1.ne'⟩
  refine ⟨one.1,fun C hc slots bits hslot fit cap => ?_⟩
  have fit' : Thin.overhead Q slots ≤ Thin.overhead Q slots + log 2 := le_add_of_nonneg_right (log_nonneg (by norm_num))
  have small := fit'.trans fit
  obtain ⟨E,_,_,ι,_,V,a,y,va⟩ := side (by omega : I+4 ≤ C) hr bound small (one.2 slots bits hslot cap)
  obtain ⟨F,_,_,κ,_,W,b,z,wb⟩ := side (by omega : I'+4 ≤ C) ht bound' small (two.2 slots bits hslot cap)
  exact merge hr ht va wb fit

#print axioms merge
#print axioms double_width
end OrbArithmetic.Sectors
