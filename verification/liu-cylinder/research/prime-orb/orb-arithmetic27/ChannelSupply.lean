import WingUniform

/-! ## The digit circuits before the choice of initial labels

Uses the Prime Orb arithmetic library and OpenAI math revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
noncomputable section
namespace OrbArithmetic.Half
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

open Clock Clock.Upgrade
open private walls from OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Finish
open private low from OrbitFits
attribute [local instance] readKnowledge

/-- Every digit is available before the initial label space is chosen. -/
def Supply (Q : DigitPrime K) (sa : ScaleParams) (H : ColdPrice K)
    (J : ColdPrice (ZMod Q.q)) (I : ℕ) (M : ℝ) (hm : 0 ≤ M) : Prop :=
  ∀ᶠ s in Scale.large Q.q sa, ∀ r : ReadFrame, Frame s r → ∀ᶠ n : ℕ in atTop,
    0 < n ∧ ∀ d : Digit s, Usable Q H J I (fixed 0 M hm) d r.F n

theorem inputs [FiniteRead]
    (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (sa : ScaleParams)
    (H : ColdPrice K) (J : ColdPrice (ZMod Q.q))
    (lo : Spread.Lows Q sa H J) (seeds : HighSeeds SeedBank.splitZ Q sa H J) :
    ∃ (I : ℕ) (M : ℝ) (hm : 0 ≤ M), Supply Q sa H J I M hm := by
  obtain ⟨B₁, bit⟩ := OrbitPads.bits K Q
  obtain ⟨B₂, job⟩ := OrbitJob.jobs AxisReflection.splitting K
  obtain ⟨L, hL⟩ := lo
  obtain ⟨C,A,ha,hC⟩ := seeds
  obtain ⟨M,hm,hM⟩ := fixed_loss Q ha
  let I := max L (D C)
  refine ⟨I,M,hm,?_⟩
  filter_upwards [hL,hC,Scale.tendsto_b.eventually
    (OrbitOptimal.uniform Q hq C (max B₁ B₂) sa.c_pos),
    Scale.tendsto_b.eventually (low Q L sa.c_pos)]
    with s lows highs sz0 hlow r hr
  obtain ⟨sz, large, _, _⟩ := sz0 s le_rfl le_rfl
  obtain ⟨lb₁, lb₂⟩ := max_le_iff.mp large
  let p₀ := fixed 0 M hm
  have hF := hr.window
  have usable : ∀ d : Digit s, ∀ᶠ n in atTop, Usable Q H J I p₀ d r.F n := by
    intro d
    by_cases hd : d.low
    · filter_upwards [lows d _ hd hF] with n hn
      obtain ⟨E,_,_,ι,_,V,l,o,z,h⟩ := hn
      refine ⟨ordinary d,_,?_,E,inferInstance,inferInstance,ι,inferInstance,V,l,o,z,
        h.mono (le_max_left L (D C))⟩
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
  filter_upwards [eventually_gt_atTop (0:ℕ),eventually_all.mpr usable] with n hn hdigits
  exact ⟨hn,hdigits⟩

theorem supply (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (sa : ScaleParams)
    (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)) :
    ∃ (I : ℕ) (M : ℝ) (hm : 0 ≤ M), Supply Q sa H J I M hm := by
  have reads : FiniteRead := finiteRead
  have masks : Mask.Law := Mask.law
  have hc : Spread.Construction := Spread.construct AxisReflection.splitting
  have hs : Spread.PulseSaturation := Spread.pulseSaturation Spread.probePropagation
    Spread.depthTransfer Probes.rulebook
  have lo := Spread.lows WingMirror.mirror hc Spread.lowPropagation hs Q hq sa H J
  have hi := localize (raw hc WingMirror.mirror hs Q hq sa H J) AxisReflection.splitting
  exact inputs Q hq sa H J lo hi

#print axioms inputs
#print axioms supply
end OrbArithmetic.Half
