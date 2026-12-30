import WidthFlex

/-! ## Choose the scale and lane count before either length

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
variable {Q : DigitPrime K} {s : Scale Q.q sa} {H : ColdPrice K} {J : ColdPrice (ZMod Q.q)}

open Clock Clock.Upgrade
open private walls from OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Finish
open private low from OrbitFits
attribute [local instance] readKnowledge

lemma fits (Q : DigitPrime K) (s : Scale Q.q sa) (slots bits : ℕ) {M : ℝ} (hm : 0 ≤ M)
    (hs : overhead Q slots ≤ s.m * Q.c) :
    limit slots Q s.m ≤ widthAt (fixed bits M hm) Q s s.m := by
  have hN : 2 * (s.m:ℝ) ≤ s.N := by
    rw [Scale.N,Nat.cast_mul,Nat.cast_pow,mul_comm]
    exact mul_le_mul_of_nonneg_left
      (by nlinarith only [show 2 ≤ (s.b:ℝ) by exact_mod_cast s.b_ge]) (Nat.cast_nonneg _)
  rw [limit_eq]
  change _ ≤ s.N * Q.c + M + credit s.N s.m
  linarith only [hs,mul_le_mul_of_nonneg_right hN Q.c_pos.le,hm,credit_nonneg s.m_le_N]

def Uniform (Q : DigitPrime K) (sa : ScaleParams) (H : ColdPrice K)
    (J : ColdPrice (ZMod Q.q)) (I : ℕ) (M : ℝ) (hm : 0 ≤ M) : Prop :=
  ∀ᶠ s in Scale.large Q.q sa,
    ∀ r : ReadFrame, r.Good → ∃ (n : ℕ) (_ : NeZero n),
    ∀ slots bits : ℕ, overhead Q slots ≤ s.m * Q.c → 2^bits ≤ Q.q^slots →
      Reach (fixed bits M hm) slots Q s H J I r n s.N

theorem uniform_digits [FiniteRead]
    (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (sa : ScaleParams)
    (H : ColdPrice K) (J : ColdPrice (ZMod Q.q))
    (lo : CanLowDigit Q sa H J) (seeds : HighSeeds SeedBank.splitZ Q sa H J) :
    ∃ (I : ℕ) (M : ℝ) (hm : 0 ≤ M), Uniform Q sa H J I M hm := by
  obtain ⟨B₁, bit⟩ := OrbitPads.bits K Q
  obtain ⟨B₂, job⟩ := OrbitJob.jobs AxisReflection.splitting K
  obtain ⟨L, hL⟩ := lo
  obtain ⟨C,A,ha,hC⟩ := seeds
  obtain ⟨M,hm,hM⟩ := fixed_loss Q ha
  let I := max L (D C)
  refine ⟨I,M,hm,?_⟩
  filter_upwards [hL,hC,Scale.tendsto_b.eventually
    (OrbitOptimal.uniform Q hq C (max B₁ B₂) sa.c_pos),
    Scale.tendsto_b.eventually (low Q I sa.c_pos)]
    with s lows highs sz0 hlow r hr
  obtain ⟨sz, large, _, _⟩ := sz0 s le_rfl le_rfl
  obtain ⟨lb₁, lb₂⟩ := max_le_iff.mp large
  let p₀ := fixed 0 M hm
  have hF := hr.aperture_profile
  have usable : ∀ d : Digit s, ∀ᶠ n in atTop, Usable Q H J I p₀ d r.F n := by
    intro d
    by_cases hd : d.low
    · filter_upwards [lows d _ hd hF] with n hn
      obtain ⟨E,_,_,ι,_,V,l,o,z,h⟩ := hn
      refine ⟨ordinary d,_,?_,E,inferInstance,inferInstance,ι,inferInstance,V,l,o,z,
        ordinary_digit hd (h.mono (le_max_left L (D C)))⟩
      unfold widthAt
      apply OrbitFits.advance d.lt
      change _ ≤ (s.N:ℝ) * Q.c + M
      linarith only [hlow s le_rfl le_rfl d hd,hm]
    obtain ⟨pr,hpr⟩ := highs d hd
    filter_upwards [hpr _ hF] with n seed
    obtain ⟨E, _, _, V, o, seed⟩ := seed
    obtain ⟨bank, valid⟩ := seed.bank
    -- Choose clock parameters, instantiate the bit theorem.
    let w := sz.params valid.M_lower valid.M_upper
    have small : w.B ^ 500 ≤ s.b := by
      rw [show w.B = sz.B from rfl]
      exact sz.B_small
    obtain ⟨bits⟩ := bit w lb₁ rfl C s.b small s.b_le_m valid.M_upper
      E V n bank.X valid.card_X bank.x bank.Ux
      (fun a j e => (valid.width_x a j e).mono sz.width_le)
      valid.holds_x (walls valid)
    let batch : Batch Q s C n := ⟨sz, State.mk E V, bank, o, valid, bits⟩
    obtain ⟨E',_,_,ι,_,V',l,o',z,h⟩ := upgrade batch (job w lb₂) d hd pr
      (width_nonneg Q (gap d+A)) hF seed.height seed.birth seed.standalone
    refine ⟨pr,_,?_,E',inferInstance,inferInstance,ι,inferInstance,V',l,o',z,
      h.mono (le_max_right L (D C))⟩
    unfold widthAt
    apply OrbitFits.advance d.lt
    change _ ≤ (s.N:ℝ) * Q.c + M
    have e := hM (gap d) (gap_one d)
    unfold gap at e ⊢
    unfold corrected
    linarith only [e]
  obtain ⟨n,hn,hdigits⟩ := ((eventually_gt_atTop 0).and (eventually_all.mpr usable)).exists
  let : NeZero n := ⟨hn.ne'⟩
  refine ⟨n,inferInstance,fun slots bits bound cap => ?_⟩
  let p := fixed bits M hm
  have hi := fits Q s slots bits hm bound
  have full : ∀ j, s.m ≤ j → j ≤ s.N → Reach p slots Q s H J I r n j := by
    intro j hlo
    induction j, hlo using Nat.le_induction with
    | base => exact fun _ => start p slots cap hi hr
    | succ j hlo ih =>
      intro hj
      obtain ⟨pr,w,fit,_,_,_,_,_,_,_,_,_,digit⟩ := hdigits ⟨j,hlo,hj⟩
      exact Reach.flex p slots (ih (Nat.le_of_lt hj)) fit hr digit
  exact full _ s.m_le_N le_rfl

theorem uniform (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (sa : ScaleParams)
    (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)) :
    ∃ (I : ℕ) (M : ℝ) (hm : 0 ≤ M), Uniform Q sa H J I M hm := by
  have reads : FiniteRead := finiteRead
  have masks : Mask.Law := Mask.law
  have hc : Construction := construct AxisReflection.splitting
  have hs : PulseSaturation := pulseSaturation probePropagation depthTransfer Probes.rulebook
  have lo := (digits AxisMirror.mirror hc lowPropagation hs Q hq sa H J).1
  have hi := localize (raw hc AxisMirror.mirror hs Q hq sa H J) AxisReflection.splitting
  exact uniform_digits Q hq sa H J lo hi

#print axioms fits
#print axioms uniform_digits
#print axioms uniform
end OrbArithmetic.Radix
