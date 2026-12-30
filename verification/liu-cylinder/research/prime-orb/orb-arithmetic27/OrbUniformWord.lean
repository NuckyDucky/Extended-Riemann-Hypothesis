import OrbFixedWidth
import OrbLocalize
import OrbFlexWord

/-!
## A fixed overhead suffices for every binary suffix length

The overhead M is chosen first. The final carrier width will separately
contain the cost of the requested number of binary positions.
The clock application adapts OrbitJob.digit.
-/
noncomputable section
namespace OrbArithmetic.Thin
open FieldTarget Filter NumberField Real
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes DigitSum Resonance Birth
open OAI.NumberTheory.Transcendence.Tensor (Plane)
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
set_option linter.concreteInstances false
variable {K : Type} [Field K] [NumberField K] {sa : ScaleParams}
variable {Q : DigitPrime K} {s : Scale Q.q sa} {H : ColdPrice K} {J : ColdPrice (ZMod Q.q)}

open Clock Clock.Upgrade
open private walls from OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Finish
open private low from OrbitFits
attribute [local instance] readKnowledge

def Uniform (Q : DigitPrime K) (sa : ScaleParams) (H : ColdPrice K)
    (J : ColdPrice (ZMod Q.q)) (I : ℕ) (M : ℝ) (hm : 0 ≤ M) : Prop :=
  ∀ b : ℕ, ∀ᶠ s in Scale.large Q.q sa,
    ∀ r : ReadFrame, r.Good → ∃ (n : ℕ) (_ : NeZero n),
      WordReach (fixed b M hm) Q s H J I r n s.N

def Usable (Q : DigitPrime K) (H : ColdPrice K) (J : ColdPrice (ZMod Q.q))
    (I : ℕ) (p : Plan) {s : Scale Q.q sa} (d : Digit s) (F : Profile) (n : ℕ) : Prop :=
  ∃ (pr : Prec d) (w : ℝ), (exp (widthAt p Q s d.j) + exp w ≤ exp (widthAt p Q s (d.j+1))) ∧
    Obtainable Q H J I d pr w F n

theorem variable_digits [FiniteRead]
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
  refine ⟨I,M,hm,fun b => ?_⟩
  filter_upwards [hL,hC,Scale.tendsto_b.eventually
    (OrbitOptimal.uniform Q hq C (max B₁ B₂) sa.c_pos),
    Scale.tendsto_b.eventually (low Q I sa.c_pos),fits_fixed Q b hm]
    with s lows highs sz0 hlow hi r hr
  obtain ⟨sz, large, _, _⟩ := sz0 s le_rfl le_rfl
  obtain ⟨lb₁, lb₂⟩ := max_le_iff.mp large
  let p := fixed b M hm
  have hF := hr.aperture_profile
  have usable : ∀ d : Digit s, ∀ᶠ n in atTop, Usable Q H J I p d r.F n := by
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
  have full : ∀ j, s.m ≤ j → j ≤ s.N → WordReach p Q s H J I r n j := by
    intro j hlo
    induction j, hlo using Nat.le_induction with
    | base => exact fun _ => start_fixed p hi hr
    | succ j hlo ih =>
      intro hj
      obtain ⟨pr,w,fit,_,_,_,_,_,_,_,_,_,digit⟩ := hdigits ⟨j,hlo,hj⟩
      exact WordReach.flex p (ih (Nat.le_of_lt hj)) fit hr digit
  exact ⟨n,inferInstance,full _ s.m_le_N le_rfl⟩

theorem uniform_word (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (sa : ScaleParams)
    (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)) :
    ∃ (I : ℕ) (M : ℝ) (hm : 0 ≤ M), Uniform Q sa H J I M hm := by
  have reads : FiniteRead := finiteRead
  have masks : Mask.Law := Mask.law
  have hc : Construction := construct AxisReflection.splitting
  have hs : PulseSaturation := pulseSaturation probePropagation depthTransfer Probes.rulebook
  have lo := (digits AxisMirror.mirror hc lowPropagation hs Q hq sa H J).1
  have hi := localize (raw hc AxisMirror.mirror hs Q hq sa H J) AxisReflection.splitting
  exact variable_digits Q hq sa H J lo hi

#print axioms variable_digits
#print axioms uniform_word
end OrbArithmetic.Thin
