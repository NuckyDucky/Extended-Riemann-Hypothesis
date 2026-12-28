import WingFlex
import WidthCarry
import SectorSide

/-! ## The final charge for one side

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

open OrbArithmetic.Thin
open OrbArithmetic.Radix (limit limit_eq Last)
open FieldTarget.WordTrial (rate)
open FieldTarget.AxisLedger (carryOverhead)
open DigitSum
attribute [local instance] readKnowledge

variable (U : Plan) (slots : ℕ)
variable {K : Type} [Field K] [NumberField K] {sa : ScaleParams}
variable {Q : DigitPrime K} {s : Scale Q.q sa}
variable {H : ColdPrice K} {J : ColdPrice (ZMod Q.q)}
variable {C n : ℕ} {R : ℝ}

/-- One way to verify the contextual comparison is to overestimate H's
read using the entire profile. The shared baseline then cancels. -/
theorem of_progress {D : ℕ} {r : ReadFrame} {E ι : Type}
    [Finite E] [Nonempty E] [Fintype ι] {V : View Plane E} {a : ι → Low Q E}
    {y w : Fin n → E → 𝓞 K}
    (p : Progress U slots s H J D r s.N V a y w) (hr : Frame s r) (hC : D + 3 ≤ C)
    (hy : limit slots Q s.m ≤ s.m * Q.c + C * √(log s.m))
    (hm : R + fee U Q + s.N * log Q.q * r.F.mass ≤ wordQuota U r Q s D s.N) :
    Last U slots Q s H J C R r.shares V a y w := by
  refine ⟨p.rich,p.low.mono ?_ ?_, fun i e => (p.output i e).mono hy, p.output, p.width, ?_, ?_⟩
  · rw [Scale.N, Nat.cast_mul, Nat.cast_pow, mul_mul_mul_comm, ← pow_two, ← pow_add]
    have : (1 : ℝ) ≤ s.b := by exact_mod_cast s.b_pos
    gcongr
    norm_num
  · calc
      _ ≤ (s.m : ℝ) ^ 3 * (s.m : ℝ) ^ D := by gcongr; exact s.N_le
      _ ≤ _ := by
        rw [mul_comm, ← pow_add]
        exact pow_le_pow_right₀ (by exact_mod_cast s.m_pos) hC
  · intro k _ A t ht i P hP
    rcases hr.placement P hP with ⟨u, hu, hg⟩ | ⟨x, rfl, hs, hj⟩
    · exact Or.inl ⟨u,p.has i u hu,hg⟩
    exact Or.inr ⟨p.tag t ht i x hs, hj⟩
  · have hread := H.readCost_le V (residue Q s.N w) r.F
    rw [log_card_vec] at hread
    have base : ∀ G : Type, [AddCommGroup G] → [Finite G] →
        H.baseline G r.shares = J.baseline G r.shares := by
      intro G _ _
      rw [H.baseline_eq, J.baseline_eq]
    have hp := p.price
    rw [ReadFrame.F, H.readCost_mask, Price.maskCost, base] at hread
    rw [ReadFrame.F, J.readCost_mask, Price.maskCost] at hp
    rw [ReadFrame.F] at hm
    have hcost := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg n)
    linear_combination hcost + hread + hp

lemma payout (Q : DigitPrime K) (I : ℕ) {s : Scale Q.q sa} {r : ReadFrame} (hr : Frame s r) (U : Plan) :
    floorPrice U Q I r + fee U Q + s.N * log Q.q * r.F.mass ≤ wordQuota U r Q s I s.N := by
  have hq := log_q_pos Q
  have hc : fee U Q ≤ Module.finrank ℚ K * (U.slack + carryOverhead Q + log 3) :=
    log_card_widthBox_le K (add_nonneg U.nonneg (AxisRadix.allowance_nonneg Q _))
  rw [wordQuota,credit_end]
  unfold floorPrice err
  linear_combination (s.N:ℝ) * log Q.q * hr.upper + hc

variable {r : ReadFrame} {G : ColdPrice K}
  {I bits : ℕ} {M loss : ℝ} {hm : 0 ≤ M} {slots : ℕ}

structure Side (Q : DigitPrime K) (s : Scale Q.q sa) (G : ColdPrice K)
    (J : ColdPrice (ZMod Q.q)) (C slots bits : ℕ) (loss : ℝ) (r : ReadFrame) (n : ℕ)
    {E ι : Type} [Finite E] [Fintype ι] (V : View Plane E)
    (a : ι → Low Q E) (y : Fin n → E → 𝓞 K) : Prop where
  adm : Admissible Q s C V a y
  half : Sectors.Half (Q:=Q) s C n V a
  short : Short (fixed bits 0 le_rfl) slots Q s.m y
  bound : ∀ j e, WidthLE (y j e) (limit slots Q s.m)
  has : ∀ j u, u ∈ r.anchors → V.center.Has u (y j)
  low : rate r * bits * log 2 - loss ≤ gain G J V a (Radix.codes (fixed bits 0 le_rfl) slots Q s.m y)

lemma side [NeZero n] (hC : I+4 ≤ C) (hr : Frame s r)
    (fit : Thin.overhead Q slots ≤ C * √(log s.m))
    (reach : Reach (fixed bits M hm) slots Q s G J I r n s.N) :
    ∃ (E : Type) (_ : Finite E) (_ : Nonempty E) (ι : Type) (_ : Fintype ι)
        (V : View Plane E) (a : ι → Low Q E) (y : Fin n → E → 𝓞 K),
      Side Q s G J C slots bits (err (fixed 0 M hm) Q I) r n V a y := by
  let p := fixed bits M hm
  obtain ⟨E,_,_,ι,_,V,a,y,w,prog⟩ := reach
  have hy : limit slots Q s.m ≤ s.m * Q.c + C * √(log s.m) := by
    rw [limit_eq]; exact add_le_add le_rfl fit
  have block := of_progress p slots prog hr (by omega : I+3 ≤ C) hy (payout Q I hr p)
  obtain ⟨W,adm,narrow,_,hx,hg⟩ := Last.realize p slots block (r := r) prog.has
  refine ⟨_,inferInstance,inferInstance,ι,inferInstance,W,_,_,adm,?_,fun i z => prog.short i z.base,narrow,hx,hg⟩
  obtain ⟨h₁,h₂⟩ := Sectors.half_budget (Q:=Q) s hC
  have u := prog.low.mono h₁ h₂
  exact ⟨adm.low.holds,u.budget,u.card,u.v_le,u.inv_s_le,u.card_S_le⟩

#print axioms of_progress
#print axioms payout
#print axioms side
end OrbArithmetic.Half
