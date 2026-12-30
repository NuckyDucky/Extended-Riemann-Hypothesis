import WingSide
import WingUniform
import SectorRange

/-! ## The two half-planes give the full leading coefficient

Uses the OpenAI math plane and price API, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
noncomputable section
namespace OrbArithmetic.Half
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

open OrbArithmetic.Radix (limit limit_eq decode complete)
open OrbArithmetic.Sectors
open FieldTarget.WordTrial (rate rate_lower)
attribute [local instance] readKnowledge
variable {G : ColdPrice K} {J : ColdPrice (ZMod Q.q)}
  {I bits : ℕ} {M loss : ℝ} {hm : 0 ≤ M}

lemma opposite {r t : ReadFrame} (hr : Frame s r) (ht : Frame s t) (P : Plane) :
    depth P ≤ r.cell.support P ∨ depth P ≤ (flipCell t.cell).support P := by
  rcases le_total (P 1) 0 with h|h
  · exact Or.inl (hr.bottom _ h)
  · right
    rw [flip_support]
    have e : depth (reflY P) = depth P := by
      unfold depth
      rw [← adjoint,final_fixed]
    rw [← e]
    exact ht.bottom _ (by simpa using h)

section
variable [Finite E] [Nonempty E] [Finite F] [Nonempty F] [Fintype ι] [Fintype κ] [NeZero n]

lemma add_mirror (G : ColdPrice K) (J : ColdPrice (ZMod Q.q))
    (hr : Frame s r) (ht : Frame s t)
    (hx : ∀ i u, u ∈ r.anchors → V.center.Has u (y i))
    (hz : ∀ i u, u ∈ t.anchors → W.center.Has u (z i)) :
    gain G J V a (Radix.codes p slots Q m y) +
      gain (mirror G) (mirror J) W b (Radix.codes p slots Q m z) - log 2 / 100 ≤
      jointGain G J (V.prod (W.map reflY)) (lows a (flipLow ∘ b)) n
        (tops Q m slots (together y z)) := by
  rw [mirror_gain]
  exact add_price G J (opposite hr ht) (held hx) (fun j => reflect_on (held hz j))

end

lemma short_sum (a₁ : Short p slots Q m y) (a₂ : Short p slots Q m z) :
    ∀ j e, (tops Q m slots (together y z) e j).val < 2^(p.bits+1) := by
  intro j e
  change (high Q m slots (y j e.1 + z j e.2)).val < _
  have h₁ := a₁ j e.1
  have h₂ := a₂ j e.2
  rw [← high_val] at h₁ h₂
  rw [high_add,pow_succ]
  refine lt_of_le_of_lt (ZMod.val_add_le _ _) ?_
  have h := ZMod.val_add_le (high Q m slots (y j e.1)) (high Q m slots (z j e.2))
  have hc : (if pass Q m slots (y j e.1) (z j e.2) then (1:ZMod (Q.q^slots)) else 0).val ≤ 1 := by
    split
    · simpa only [Nat.cast_one] using
        (show ((↑(1:ℕ) : ZMod (Q.q^slots))).val ≤ 1 by rw [ZMod.val_natCast]; exact Nat.mod_le _ _)
    · simp
  omega

lemma scale_error (cap : 2^bits ≤ Q.q^slots)
    (bound : overhead Q slots ≤ s.m * Q.c) :
    (s.N:ℝ)⁻¹ * ((bits:ℝ)*log 2) ≤ log Q.q := by
  have hs : (slots:ℝ) ≤ s.m := by
    apply le_of_mul_le_mul_right _ Q.c_pos
    unfold overhead at bound
    exact (le_add_of_nonneg_right Q.C_pos.le).trans bound
  have b : (2:ℝ)^bits ≤ (Q.q:ℝ)^slots := by exact_mod_cast cap
  have l := log_le_log (by positivity) b
  rw [log_pow,log_pow] at l
  have hn : 0 < (s.N:ℝ) := by exact_mod_cast s.m_pos.trans_le s.m_le_N
  rw [inv_mul_le_iff₀ hn]
  exact l.trans (mul_le_mul_of_nonneg_right (hs.trans (by exact_mod_cast s.m_le_N)) (log_nonneg (by exact_mod_cast Q.q_one_lt.le)))

def Witness (Q : DigitPrime K) (s : Scale Q.q sa) (G : ColdPrice K)
    (J : ColdPrice (ZMod Q.q)) (C slots bits n : ℕ) (B price : ℝ) : Prop :=
  ∃ (E : Type) (_ : Finite E) (_ : Nonempty E) (ι : Type) (_ : Fintype ι)
      (V : View Plane E) (a : ι → Low Q E) (y : Fin n → E → 𝓞 K),
    Admissible Q s C V a y ∧
    (∀ j e, WidthLE (y j e) (s.m * Q.c + B)) ∧
    (∀ j e, (tops Q s.m slots y e j).val < 2^(bits+1)) ∧
    price ≤ jointGain G J V a n (tops Q s.m slots y)

lemma merge [Finite E] [Nonempty E] [Finite F] [Nonempty F] [Fintype ι] [Fintype κ] [NeZero n]
    {loss' : ℝ} (hr : Frame s r) (ht : Frame s t)
    (one : Side Q s G J C slots bits loss r n V a y)
    (two : Side Q s (mirror G) (mirror J) C slots bits loss' t n W b z)
    (cap : 2^bits ≤ Q.q^slots) (bound : Thin.overhead Q slots ≤ s.m * Q.c)
    (fit : Thin.overhead Q slots + log 2 ≤ C * √(log s.m)) :
    Witness Q s G J C slots bits n (Thin.overhead Q slots + log 2)
      ((bits * log 2) / 100 - (loss + loss' + log 2 / 100 + log Q.q / 50)) := by
  have h := add_mirror (m:=s.m) (slots:=slots) (p:=fixed bits 0 le_rfl)
    (a:=a) (b:=b) G J hr ht one.has two.has
  have good : limit slots Q s.m + log 2 ≤ s.m * Q.c + C * √(log s.m) := by
    rw [limit_eq,add_assoc]
    exact add_le_add le_rfl fit
  obtain ⟨adm,narrow⟩ := tag_pair one.adm (mirror_tag two.adm) one.half
    (low_ok two.half) one.bound two.bound good
  refine ⟨_,inferInstance,inferInstance,_,inferInstance,_,_,_,adm,?_,short_sum one.short two.short,?_⟩
  · rw [← add_assoc,← limit_eq]
    exact narrow
  · have nonneg : 0 ≤ (bits:ℝ) * log 2 := mul_nonneg (by positivity) (log_nonneg (by norm_num))
    have lo := hr.width
    have hi := ht.width
    linarith only [one.low,two.low,h,mul_le_mul_of_nonneg_right lo nonneg,
      mul_le_mul_of_nonneg_right hi nonneg,scale_error cap bound]

theorem double_width (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (sa : ScaleParams)
    (G : ColdPrice K) (J : ColdPrice (ZMod Q.q)) :
    ∃ (C₀ : ℕ) (loss : ℝ), ∀ᶠ s in Scale.large Q.q sa, ∀ᶠ n : ℕ in atTop,
    0 < n ∧ ∀ C : ℕ, C₀ ≤ C → ∀ slots bits : ℕ,
    Thin.overhead Q slots ≤ s.m * Q.c → Thin.overhead Q slots + log 2 ≤ C * √(log s.m) →
    2^bits ≤ Q.q^slots →
    Witness Q s G J C slots bits n (Thin.overhead Q slots + log 2)
      ((bits * log 2) / 100 - loss) := by
  obtain ⟨I,M,hm,h⟩ := all_lanes Q hq sa G J
  obtain ⟨I',M',hm',h'⟩ := all_lanes Q hq sa (mirror G) (mirror J)
  refine ⟨max I I'+4,err (fixed 0 M hm) Q I + err (fixed 0 M' hm') Q I' + log 2 / 100 + log Q.q / 50,?_⟩
  filter_upwards [h,h'] with s hs hs'
  obtain ⟨r,hr⟩ := exists_frame s
  filter_upwards [hs r hr,hs' r hr] with n one two
  have : NeZero n := ⟨one.1.ne'⟩
  refine ⟨one.1,fun C hc slots bits hslot fit cap => ?_⟩
  have fit' : Thin.overhead Q slots ≤ Thin.overhead Q slots + log 2 := le_add_of_nonneg_right (log_nonneg (by norm_num))
  have small := fit'.trans fit
  obtain ⟨E,_,_,ι,_,V,a,y,va⟩ := side (by omega : I+4 ≤ C) hr small (one.2 slots bits hslot cap)
  obtain ⟨F,_,_,κ,_,W,b,z,wb⟩ := side (by omega : I'+4 ≤ C) hr small (two.2 slots bits hslot cap)
  exact merge hr hr va wb cap hslot fit

#print axioms short_sum
#print axioms scale_error
#print axioms merge
#print axioms double_width
end OrbArithmetic.Half
