import BudgetWalk

/-! ## Carry the strengthened price through the original readout

Adapted from ChannelEnd with matching widths and carries.

Uses the Prime Orb arithmetic library and OpenAI math revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
noncomputable section
namespace OrbArithmetic.Channel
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

open OrbArithmetic.Radix (limit)
open OrbArithmetic.Half (Frame wordQuota)
variable {D : ℕ} {r : ReadFrame} {X : Type} [Finite X] [Nonempty X] {n : ℕ}

open FieldTarget.AxisLedger (Extended liftPart)
open private Thin.carryView from OrbThinCarry
attribute [local instance] readKnowledge
variable {C slots : ℕ} {M : ℝ} {hm : 0 ≤ M}


open PrimeOrb.Reserve

/-- The only part of the precision loss that persists at large scales. -/
def durable (p : Plan) (Q : DigitPrime K) (D : ℕ) :=
  (offset Q.q)⁻¹ * penalty Q D + fee p Q

def temporary (Q : DigitPrime K) (s : Scale Q.q sa) (D : ℕ) :=
  4 / (s.N:ℝ) * penalty Q D + startDebit Q s

lemma budget_payout (Q : DigitPrime K) (D : ℕ) {s : Scale Q.q sa}
    {r : ReadFrame} (hr : Frame s r) (p : Plan) :
    -(durable p Q D + temporary Q s D) + fee p Q + s.N * log Q.q * r.F.mass ≤
      budgetQuota Q s D s.N := by
  have hq := log_q_pos Q
  have hf := mul_le_mul_of_nonneg_right (PrimeOrb.Reserve.final (offset Q.q) s.N)
    (penalty_nonneg Q D)
  unfold durable temporary budgetQuota
  linear_combination (s.N:ℝ) * log Q.q * hr.upper + hf

lemma budget_realize (hC : D+4 ≤ C) (hr : Frame s r)
    (fit : overhead Q slots ≤ C * √(log s.m)) (small : overhead Q slots ≤ s.m * Q.c)
    (hdigits : ∀ d : Digit s, Half.BudgetDigit Q H J D (fixed 0 M hm) d r.F n)
    (B : View Plane X) (u : X → Fin n → ZMod (Q.q^slots)) (held : ∀ t ∈ r.anchors, B.Has t u) :
    ∃ (E : Type) (_ : Finite E) (_ : Nonempty E) (ι : Type) (_ : Fintype ι)
      (V : View Plane E) (a : ι → Low Q E) (y : Fin n → E → 𝓞 K) (proj : E → X),
      Result Q s H J C slots (durable (fixed 0 M hm) Q D + temporary Q s D) B u V a y proj := by
  have reads : FiniteRead := finiteRead
  let p := fixed 0 M hm
  obtain ⟨E,_,_,ι,_,V,a,y,w,proj,b⟩ := budget_steps slots hr small hdigits B u held
  have hy : limit slots Q s.m ≤ s.m * Q.c + C * √(log s.m) := by
    rw [Radix.limit_eq]; exact add_le_add le_rfl fit
  let f := r.shares
  obtain ⟨c,hc⟩ := exists_carry p b.width
  let W := Thin.carryView p V f c
  have close : V.comap Shares.base ≤ W := (V.comap_le_read _ _).trans le_sup_left
  have hclose : V.comap Shares.base ≤ W.center := close.trans le_sup_left
  obtain ⟨h₁,h₂⟩ := Sectors.half_budget (Q:=Q) s hC
  have low := (b.low.mono h₁ h₂).pull hclose
  refine ⟨_,inferInstance,inferInstance,ι,inferInstance,W,fun i => (a i).comap Shares.base,
    fun i => y i ∘ Shares.base,proj ∘ Shares.base,?_,low,fun _ _ _ h => b.base (close h),
    fun i e => b.output i e.base,fun i e => b.high i e.base,b.onto.comp Shares.base_surjective,?_⟩
  · refine ⟨low.mono (half_le_self (by positivity)) (half_le_self (by positivity)),
      fun i e => (b.output i e.base).mono hy, ?_⟩
    intro k _ A t ht i P hP
    rcases hr.placement P hP with ⟨v,hv,hg⟩ | ⟨x,hx,hs,hj⟩
    · exact ht.available.pass (View.Has.holds fun _ _ h => b.has i v hv (hclose h)) hg
    have hdiff := b.tag (t.project _) (ht.project hclose) i x hs
    rw [← hx] at hdiff
    change A.Pass s.m (t.eval ((w i - y i) ∘ Shares.base)) P at hdiff
    suffices hw : A.Pass s.m (t.eval (w i ∘ Shares.base)) P by
      have h := hw.sub hdiff
      rw [← map_sub] at h
      convert h using 2
      exact funext fun _ => (sub_sub_cancel ..).symm
    rw [hc i, map_add, map_sum]
    apply SpectralAlgebra.Pass.add
    · refine A.pass_sum fun j _ => ?_
      obtain ⟨u, hu, hg⟩ := hj j
      refine ht.available.pass (View.Has.holds fun z z' h => ?_) hg
      have ez : z.part j = z'.part j := V.has_read_part _ _ j u hu h.1.1
      rw [liftPart, liftPart, ez]
    · have haxis : ((3 / 4 : ℝ) : EReal) < P.coord axis := by
        have he : P.coord axis = P.s := by
          unfold Momentum.s
          apply congrArg P.coord
          ext i
          fin_cases i <;> simp
        rw [he,hP]
        exact EReal.coe_lt_coe_iff.mpr (by norm_num : (3:ℝ) / 4 < 1)
      refine ht.available.pass (View.Has.holds fun z z' h => ?_) haxis
      rw [h.1.2 rfl]
  intro U
  have hH := (H.center_sup_le (V.read (residue Q s.N w) f) _).trans
    (add_le_add le_rfl (H.center_copy_le axis c))
  have w₀ := OAI.NumberTheory.Transcendence.Tensor.Flat.Cap.width_pair 0 axis
  rw [dist_zero_left,norm_axis] at w₀
  have hH' : H.center (V.read (residue Q s.N w) f ⊔ View.copy axis c) ≤
      H.center (V.read (residue Q s.N w) f) + log (Nat.card (Fin n → Box p Q)) := by
    refine hH.trans_eq (congrArg (_ + ·) ?_)
    refine Eq.trans ?_ ((congrArg (· * log (Nat.card (Fin n → Box p Q))) w₀).trans (one_mul _))
    congr 2
    ext x
    simp
  rw [log_card_fin_fun] at hH'
  have hJ :
      J.center ((V.withLows a ⊔ U.comap proj).read (residue Q s.N w) f) ≤
        J.center (W.withLows (fun i => (a i).comap Shares.base) ⊔ U.comap (proj ∘ Shares.base)) := by
    apply J.center_mono
    rintro _ _ _ ⟨⟨⟨⟨hV, hshare⟩, _⟩, hl⟩, hu⟩
    exact ⟨⟨⟨hV, hl⟩, hu⟩, hshare⟩
  have hread := H.readCost_le V (residue Q s.N w) r.F
  rw [log_card_vec] at hread
  have base : ∀ G : Type, [AddCommGroup G] → [Finite G] →
      H.baseline G r.shares = J.baseline G r.shares := by
    intro G _ _
    rw [H.baseline_eq, J.baseline_eq]
  have hp := b.price U
  have hm' := budget_payout Q D hr p
  rw [ReadFrame.F, H.readCost_mask, Price.maskCost, base] at hread
  rw [ReadFrame.F, J.readCost_mask, Price.maskCost] at hp
  rw [ReadFrame.F] at hm'
  have hcost := mul_le_mul_of_nonneg_left hm' (Nat.cast_nonneg n)
  rw [charge_comap]
  unfold W Thin.carryView at hJ ⊢
  unfold f at hJ hH' ⊢
  unfold fee at hcost
  linear_combination hH' + hJ + hcost + hread + hp

#print axioms budget_payout
#print axioms budget_realize
end OrbArithmetic.Channel
