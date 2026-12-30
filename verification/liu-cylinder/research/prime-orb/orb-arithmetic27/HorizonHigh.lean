import WingHigh
import ArcHorizon

/-! ## High digits at half-angle precision across the full range of scales

Uses the Prime Orb arithmetic library and OpenAI math revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
noncomputable section
namespace OrbArithmetic.Horizon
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

open OrbArithmetic.Half
open private OrbArithmetic.Thin.bank from OrbPulse
open private Half.makeSeed from WingHigh

def HighSeeds (Z : ℕ → ℝ → ℝ)
    (Q : DigitPrime K) (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)) :
    Prop :=
  ∃ (C : ℕ) (A : ℝ), 1 ≤ A ∧ ∀ᶠ (z : Varying.Scales Q.q) in Varying.horizon Q.q, let s := z.2
    ∀ d : Digit s, ¬ d.low → ∃ pr : Prec d, ∀ F : Profile, Window s F →
      ∀ᶠ n in atTop, ∃ (E : Type) (_ : Finite E) (_ : Nonempty E)
        (V : View Plane E) (o : Fin n → E → 𝓞 K),
        Half.Seed Z Q H J C d pr (pulseWidth Q (gap d+A)) F V o

theorem raw (hc : Spread.Construction) (mirror : Reflection.Wing.Bound) (hs : Spread.PulseSaturation)
    (Q : DigitPrime K) (hq : 10^6 ≤ Q.q)
    (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)) :
    HighSeeds SeedBank.rawZ Q H J := by
  obtain ⟨b, hb⟩ := hc K
  let A := max 1 (max b (max (exp (Initial.height Q)) (max (exp Q.q) (1000*(Q.q:ℝ)^2))))
  have ha : 1 ≤ A := by exact le_max_left ..
  refine ⟨exponent,A,ha,?_⟩
  filter_upwards [Varying.tl.eventually
    (eventually_ge_atTop A)] with z hm s d hd
  let pr := focused hd ha hm
  let x := gap d + A
  have hx : A ≤ x := le_add_of_nonneg_left (by linarith [gap_one d])
  have hx1 := ha.trans hx
  have ha4 := hx.trans (le_self_pow₀ hx1 (show 4 ≠ 0 by decide))
  obtain ⟨_,hpb,hi,hqB,hsec⟩ : 1 ≤ x^4 ∧ b ≤ x^4 ∧ exp (Initial.height Q) ≤ x^4 ∧
      exp Q.q ≤ x^4 ∧ 1000*(Q.q:ℝ)^2 ≤ x^4 := by
    simpa only [A,max_le_iff] using ha4
  have hq' : (10:ℝ)^6 ≤ Q.q := by exact_mod_cast hq
  have hR : 100 * (Q.q:ℝ) ≤ x^4 := by nlinarith only [hsec,hq']
  let p : Params Q.q :=
    { k := Q.q
      B := x^4
      q_ge := Q.q_one_lt
      k_ge := Q.q_one_lt
      k_pow := ⟨1,(pow_one _).symm⟩
      k_le := by linarith only [hq',hR]
      q_bound := hR
      B_ge := by linarith only [hR,hq'] }
  have input : Initial.height Q ≤ log p.B := (le_log_iff_exp_le p.B_pos).mpr hi
  have prime : (Q.q:ℝ) ≤ log p.B := (le_log_iff_exp_le p.B_pos).mpr hqB
  have fine : p.B ≤ d.R := fine_high hd ha hm
  have eq : p.B⁻¹ = pr.τ^2 := by
    change (x^4)⁻¹ = ((x^2)⁻¹)^2
    rw [inv_pow,← pow_mul]
  have bw := OrbArithmetic.Thin.bank Q hq d p rfl fine prime
  refine ⟨pr,?_⟩
  intro F hf
  filter_upwards [Half.makeSeed mirror hs H J d pr hf p rfl hsec fine eq bw] with n ok
  have hn : Spread.Narrow (Initial.input (n := n) Q) (Real.log p.B) :=
    fun l e ↦ ⟨(Initial.width_fst Q l e).mono input, (Initial.width_snd Q l e).mono input⟩
  obtain ⟨T, f, born, setup, ctrl, input, fork, final, narrow, h₁, h₂⟩ :=
    hb p hpb (Spread.Entry.start p n) Initial.ctrl (Initial.input Q)
      (Spread.Entry.holds_ctrl p n) (Spread.Entry.held_input n Q p) hn
  let r : Spread.Realization Q p n := ⟨T, f, born, setup, ctrl, input, fork, final, narrow, h₁, h₂⟩
  have h : p.k * log p.B ^ 4 = pulseWidth Q (gap d + A) := by
    change (Q.q:ℝ) * log (x^4) ^ 4 = (Q.q:ℝ) * (4*log x)^4
    rw [log_pow]
    norm_num
  refine ⟨r.T.E,inferInstance,inferInstance,r.T.view,r.o,?_⟩
  rw [← h]
  exact ok r

open Reflection
open private SeedBank.exists_split SeedBank.eventually_settings from
  OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Seed.Localize

theorem localize [FiniteRead]
    (h : HighSeeds SeedBank.rawZ Q H J) (split : Fan.SplittingThm) :
    HighSeeds SeedBank.splitZ Q H J := by
  obtain ⟨C,A,ha,h⟩ := h
  obtain ⟨threshold,hsp⟩ := split K
  refine ⟨C+5,A,ha,?_⟩
  filter_upwards [h, Varying.large_m.eventually (SeedBank.eventually_settings C threshold)]
    with z hs hsettings s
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

#print axioms raw
#print axioms localize
end OrbArithmetic.Horizon
