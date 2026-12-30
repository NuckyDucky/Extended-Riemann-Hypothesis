import BudgetSeeds
import OrbPulseCap

/-! ## Use the smaller height on the original digit bank

This specializes the proofs from EnvelopeSeeds and the credited Orb
sources to a maximum of the fourth root and the shifted gap. Retain
both lower bounds on the same A for packing the actual carry alphabet.
Uses OpenAI math 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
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

open private OrbArithmetic.Thin.bank from OrbPulse

open private makeSeed from WingHigh
open PrimeOrb.Reserve
open PrimeOrb.Pulse (point root)

def PulseSeeds (C₀ : ℕ) (Z : ℕ → ℝ → ℝ)
    (Q : DigitPrime K) (sa : ScaleParams) (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)) :
    Prop :=
  ∃ (C : ℕ) (A : ℝ), C₀ ≤ C ∧ 1 ≤ A ∧ exp Q.q ≤ A ∧ exp (Initial.height Q) ≤ A ∧ ∀ᶠ s in Scale.large Q.q sa,
    ∀ d : Digit s, ¬ d.low → ∃ pr : Prec d, Fast pr ∧ ∀ F : Profile, Window s F →
      ∀ᶠ n in atTop, ∃ (E : Type) (_ : Finite E) (_ : Nonempty E)
        (V : View Plane E) (o : Fin n → E → 𝓞 K),
        Seed Z Q H J C d pr (pulseWidth Q (point Q.q A (gap d))) F V o
theorem pulse_cap_raw (hc : Spread.Construction) (mirror : Reflection.Wing.Bound) (hs : Spread.PulseSaturation)
    (Q : DigitPrime K) (hq : 10^6 ≤ Q.q) (sa : ScaleParams)
    (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)) :
    PulseSeeds exponent SeedBank.rawZ Q sa H J := by
  obtain ⟨b, hb⟩ := hc K
  let A := max 1 (max b (max (exp (Initial.height Q)) (max (exp Q.q) (1000*(Q.q:ℝ)^2))))
  have ha : 1 ≤ A := by exact le_max_left ..
  have hxq : exp Q.q ≤ A :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hinit : exp (Initial.height Q) ≤ A :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨exponent,A,le_rfl,ha,hxq,hinit,?_⟩
  filter_upwards [(tendsto_log_atTop.comp Scale.tendsto_m_real).eventually
    (eventually_ge_atTop (root A))] with s hm d hd
  change root A ≤ log s.m at hm
  let x := point Q.q A (gap d)
  obtain ⟨ha4,hx1,hx⟩ := PrimeOrb.Pulse.at_point (q:=Q.q) (zero_lt_one.trans_le ha) (gap_one d)
  let z := x - gap d
  have hz : 1 ≤ z := by unfold z x; linarith only [offset_one Q.q_one_lt,hx]
  have hm' : z ≤ log s.m := by
    have hw := PrimeOrb.Pulse.offset_le hq hxq
    have hl := gap_one d
    unfold z x point
    rw [sub_le_iff_le_add]
    exact max_le (by linarith) (by linarith)
  have defx : gap d + z = x := by unfold z; ring
  let pr := focused hd hz hm'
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
  have fine : p.B ≤ d.R := by
    change x^4 ≤ d.R
    rw [← defx]
    exact fine_high hd hz hm'
  have eq : p.B⁻¹ = pr.τ^2 := by
    change (x^4)⁻¹ = (((gap d+z)^2)⁻¹)^2
    rw [defx,inv_pow,← pow_mul]
  have bw := OrbArithmetic.Thin.bank Q hq d p rfl fine prime
  have fast : Fast pr := by
    intro _
    change ((gap d+z)^2)⁻¹ ≤ _
    rw [defx]
    have hpos := offset_one Q.q_one_lt
    have hgap := gap_one d
    apply inv_anti₀ (pow_pos (by linarith : 0 < gap d+offset Q.q) _)
    exact pow_le_pow_left₀ (by linarith) hx _
  refine ⟨pr,fast,?_⟩
  intro F hf
  filter_upwards [makeSeed mirror hs H J d pr hf p rfl hsec fine eq bw] with n ok
  have hn : Spread.Narrow (Initial.input (n := n) Q) (Real.log p.B) :=
    fun l e ↦ ⟨(Initial.width_fst Q l e).mono input, (Initial.width_snd Q l e).mono input⟩
  obtain ⟨T, f, born, setup, ctrl, input, fork, final, narrow, h₁, h₂⟩ :=
    hb p hpb (Spread.Entry.start p n) Initial.ctrl (Initial.input Q)
      (Spread.Entry.holds_ctrl p n) (Spread.Entry.held_input n Q p) hn
  let r : Spread.Realization Q p n := ⟨T, f, born, setup, ctrl, input, fork, final, narrow, h₁, h₂⟩
  have h : p.k * log p.B ^ 4 = pulseWidth Q (point Q.q A (gap d)) := by
    change (Q.q:ℝ) * log (x^4) ^ 4 = (Q.q:ℝ) * (4*log x)^4
    rw [log_pow]
    norm_num
  refine ⟨r.T.E,inferInstance,inferInstance,r.T.view,r.o,?_⟩
  rw [← h]
  exact ok r

open Reflection
open private SeedBank.exists_split SeedBank.eventually_settings from
  OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Seed.Localize

theorem pulse_cap_localize [FiniteRead]
    (h : PulseSeeds exponent SeedBank.rawZ Q sa H J) (split : Fan.SplittingThm) :
    PulseSeeds (exponent+5) SeedBank.splitZ Q sa H J := by
  obtain ⟨C,A,hc₀,ha,hxq,hinit,h⟩ := h
  obtain ⟨threshold,hsp⟩ := split K
  refine ⟨C+5,A,Nat.add_le_add_right hc₀ 5,ha,hxq,hinit,?_⟩
  filter_upwards [h, Scale.tendsto_m.eventually (SeedBank.eventually_settings C threshold)]
    with s hs hsettings
  obtain ⟨hm, hl, B, hB, hB', hz, hw, hc, herr⟩ := hsettings
  intro d hd
  obtain ⟨pr,fast,hpr⟩ := hs d hd
  refine ⟨pr,fast,?_⟩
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

open Clock Clock.Upgrade
open private walls from OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Finish
open private low from OrbitFits
attribute [local instance] readKnowledge


/-- Once a bank and low exponent are selected, the width calculation
can be changed without reselecting either. -/
def PulseOffers (Q : DigitPrime K) (sa : ScaleParams) (H : ColdPrice K)
    (J : ColdPrice (ZMod Q.q)) : Prop :=
  ∃ (I : ℕ) (A : ℝ), 20000600 ≤ I ∧ 1 ≤ A ∧ exp Q.q ≤ A ∧ exp (Initial.height Q) ≤ A ∧
    ∀ M : ℝ, ∀ hm : 0 ≤ M, (∀ k : ℝ, 1 ≤ k →
      Q.C + pulseWidth Q (point Q.q A k) + log 2 + log (k^2) ≤ Q.c*k + M) →
        BudgetSupply Q sa H J I M hm

theorem pulse_cap_inputs [FiniteRead]
    (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (sa : ScaleParams)
    (H : ColdPrice K) (J : ColdPrice (ZMod Q.q))
    (lo : Spread.Lows Q sa H J) (seeds : PulseSeeds (exponent+5) SeedBank.splitZ Q sa H J) :
    PulseOffers Q sa H J := by
  obtain ⟨B₁, bit⟩ := OrbitPads.bits K Q
  obtain ⟨B₂, job⟩ := OrbitJob.jobs AxisReflection.splitting K
  obtain ⟨L, hL⟩ := lo
  obtain ⟨C,A,hC₀,ha,hxq,hinit,hC⟩ := seeds
  let I := max L (D C)
  have hI : 20000600 ≤ I := by
    refine le_trans ?_ (le_max_right L (D C))
    unfold D
    change 200000 + 5 ≤ C at hC₀
    omega
  refine ⟨I,A,hI,ha,hxq,hinit,?_⟩
  intro M hm hM
  filter_upwards [hL,hC,Scale.tendsto_b.eventually
    (OrbitOptimal.uniform Q hq C (max B₁ B₂) sa.c_pos),
    Scale.tendsto_b.eventually (low Q L sa.c_pos)]
    with s lows highs sz0 hlow r hr
  obtain ⟨sz, large, _, _⟩ := sz0 s le_rfl le_rfl
  obtain ⟨lb₁, lb₂⟩ := max_le_iff.mp large
  let p₀ := fixed 0 M hm
  have hF := hr.window
  have usable : ∀ d : Digit s, ∀ᶠ n in atTop, BudgetDigit Q H J I p₀ d r.F n := by
    intro d
    by_cases hd : d.low
    · filter_upwards [lows d _ hd hF] with n hn
      obtain ⟨E,_,_,ι,_,V,l,o,z,h⟩ := hn
      refine ⟨ordinary d,_,fun h => (h hd).elim,?_,E,inferInstance,inferInstance,ι,inferInstance,V,l,o,z,
        h.mono (le_max_left L (D C))⟩
      unfold widthAt
      apply OrbitFits.advance d.lt
      change _ ≤ (s.N:ℝ) * Q.c + M
      linarith only [hlow s le_rfl le_rfl d hd,hm]
    obtain ⟨pr,fast,hpr⟩ := highs d hd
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
      (width_nonneg Q (point Q.q A (gap d))) hF seed.height seed.birth seed.standalone
    refine ⟨pr,_,fast,?_,E',inferInstance,inferInstance,ι,inferInstance,V',l,o',z,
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

theorem pulse_cap_supply (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (sa : ScaleParams)
    (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)) :
    PulseOffers Q sa H J := by
  have reads : FiniteRead := finiteRead
  have masks : Mask.Law := Mask.law
  have hc : Spread.Construction := Spread.construct AxisReflection.splitting
  have hs : Spread.PulseSaturation := Spread.pulseSaturation Spread.probePropagation
    Spread.depthTransfer Probes.rulebook
  have lo := Spread.lows WingMirror.mirror hc Spread.lowPropagation hs Q hq sa H J
  have hi := pulse_cap_localize (pulse_cap_raw hc WingMirror.mirror hs Q hq sa H J) AxisReflection.splitting
  exact pulse_cap_inputs Q hq sa H J lo hi



#print axioms pulse_cap_raw
#print axioms pulse_cap_localize
#print axioms pulse_cap_inputs
#print axioms pulse_cap_supply
end OrbArithmetic.Half
