import OrbPulse

/-!
## Keep the raw observation width through localization

Based on Resonance/Seed/Localize, OpenAI math revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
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

open Reflection
open private SeedBank.exists_split SeedBank.eventually_settings from
  OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Seed.Localize

theorem localize [FiniteRead]
    (h : HighSeeds SeedBank.rawZ Q sa H J) (split : Fan.SplittingThm) :
    HighSeeds SeedBank.splitZ Q sa H J := by
  obtain ⟨C,A,ha,h⟩ := h
  obtain ⟨threshold,hsp⟩ := split K
  refine ⟨C+5,A,ha,?_⟩
  filter_upwards [h, Scale.tendsto_m.eventually (SeedBank.eventually_settings C threshold)]
    with s hs hsettings
  obtain ⟨hm, hl, B, hB, hB', hz, hw, hc, herr⟩ := hsettings
  intro d hd
  obtain ⟨pr,hpr⟩ := hs d hd
  refine ⟨pr,?_⟩
  intro F hF
  filter_upwards [hpr F hF] with n hn
  obtain ⟨E, _, _, V, o, ho⟩ := hn
  let S : State := ⟨E, V⟩
  obtain ⟨bank, hb⟩ := ho.bank
  have hq : 1 ≤ (Q.q : ℝ) := by exact_mod_cast Q.prime_q.one_lt.le
  obtain ⟨T, f, hf, bank', hb'⟩ := SeedBank.exists_split (S := S) hb hq hm hl
    (hsp B hB') hB hz hw hc
  have he : n * ((s.m:ℝ)^C * (1/B)) + n * (C * pr.τ^2) ≤ n * ((C+5:ℕ) * pr.τ^2) := by
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have hb : (s.m:ℝ)^C * (1/B) ≤ pr.τ^2 :=
      herr.trans ((one_div_le_one_div_of_le d.R_pos d.R_upper).trans (by
        rw [one_div]; exact pr.fine))
    push_cast
    linarith only [hb,sq_nonneg pr.τ]
  refine ⟨T.E, inferInstance, inferInstance, T.view, (fun i ↦ o i ∘ f), ?_⟩
  refine ⟨?_, ho.standalone.pull hf he, ?_, bank', hb'⟩
  · obtain ⟨b, hb⟩ := hf.nominal
    linarith only [he, ho.birth, (hb.interval H).2, (hb.interval J).1]
  · intro i e
    exact ho.height i (f e)

#print axioms localize
end OrbArithmetic.Thin
