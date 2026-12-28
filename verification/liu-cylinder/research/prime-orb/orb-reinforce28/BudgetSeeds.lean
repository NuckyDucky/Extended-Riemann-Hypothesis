import ChannelSupply
import OrbReserve

/-! ## Keep the chosen precision through localization and upgrading

Adapted from WingHigh and ChannelSupply. The same high precision, widths,
frame quantifiers and costs are preserved at every application.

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

open private OrbArithmetic.Thin.bank from OrbPulse

open private makeSeed from WingHigh
open PrimeOrb.Reserve

def Fast {q : ℕ} {u : Scale q sa} {d : Digit u} (pr : Prec d) : Prop :=
  ¬ d.low → pr.τ ≤ ((gap d + offset q)^2)⁻¹

def BudgetSeeds (C₀ : ℕ) (Z : ℕ → ℝ → ℝ)
    (Q : DigitPrime K) (sa : ScaleParams) (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)) :
    Prop :=
  ∃ (C : ℕ) (A : ℝ), C₀ ≤ C ∧ 1 ≤ A ∧ ∀ᶠ s in Scale.large Q.q sa,
    ∀ d : Digit s, ¬ d.low → ∃ pr : Prec d, Fast pr ∧ ∀ F : Profile, Window s F →
      ∀ᶠ n in atTop, ∃ (E : Type) (_ : Finite E) (_ : Nonempty E)
        (V : View Plane E) (o : Fin n → E → 𝓞 K),
        Seed Z Q H J C d pr (pulseWidth Q (gap d+A)) F V o
theorem budget_raw (hc : Spread.Construction) (mirror : Reflection.Wing.Bound) (hs : Spread.PulseSaturation)
    (Q : DigitPrime K) (hq : 10^6 ≤ Q.q) (sa : ScaleParams)
    (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)) :
    BudgetSeeds exponent SeedBank.rawZ Q sa H J := by
  obtain ⟨b, hb⟩ := hc K
  let A := max 1 (max b (max (exp (Initial.height Q)) (max (exp Q.q) (1000*(Q.q:ℝ)^2))))
  have ha : 1 ≤ A := by exact le_max_left ..
  refine ⟨exponent,A,le_rfl,ha,?_⟩
  filter_upwards [(tendsto_log_atTop.comp Scale.tendsto_m_real).eventually
    (eventually_ge_atTop A)] with s hm d hd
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
  have aq : offset Q.q ≤ A :=
    (le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))
  have fast : Fast pr := by
    intro _
    change ((gap d+A)^2)⁻¹ ≤ _
    have hpos := offset_one Q.q_one_lt
    have hgap := gap_one d
    apply inv_anti₀ (pow_pos (by linarith : 0 < gap d+offset Q.q) _)
    exact pow_le_pow_left₀ (by linarith) (add_le_add le_rfl aq) _
  refine ⟨pr,fast,?_⟩
  intro F hf
  filter_upwards [makeSeed mirror hs H J d pr hf p rfl hsec fine eq bw] with n ok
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

theorem budget_localize [FiniteRead]
    (h : BudgetSeeds exponent SeedBank.rawZ Q sa H J) (split : Fan.SplittingThm) :
    BudgetSeeds (exponent+5) SeedBank.splitZ Q sa H J := by
  obtain ⟨C,A,hc₀,ha,h⟩ := h
  obtain ⟨threshold,hsp⟩ := split K
  refine ⟨C+5,A,Nat.add_le_add_right hc₀ 5,ha,?_⟩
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

def BudgetDigit (Q : DigitPrime K) (H : ColdPrice K) (J : ColdPrice (ZMod Q.q))
    (I : ℕ) (p : Plan) {s : Scale Q.q sa} (d : Digit s) (F : Profile) (n : ℕ) : Prop :=
  ∃ (pr : Prec d) (w : ℝ), Fast pr ∧ (exp (widthAt p Q s d.j) + exp w ≤ exp (widthAt p Q s (d.j+1))) ∧
    Obtainable Q H J I d pr w F n

/-- Every digit is available before the initial label space is chosen. -/
def BudgetSupply (Q : DigitPrime K) (sa : ScaleParams) (H : ColdPrice K)
    (J : ColdPrice (ZMod Q.q)) (I : ℕ) (M : ℝ) (hm : 0 ≤ M) : Prop :=
  ∀ᶠ s in Scale.large Q.q sa, ∀ r : ReadFrame, Frame s r → ∀ᶠ n : ℕ in atTop,
    0 < n ∧ ∀ d : Digit s, BudgetDigit Q H J I (fixed 0 M hm) d r.F n

theorem budget_inputs [FiniteRead]
    (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (sa : ScaleParams)
    (H : ColdPrice K) (J : ColdPrice (ZMod Q.q))
    (lo : Spread.Lows Q sa H J) (seeds : BudgetSeeds (exponent+5) SeedBank.splitZ Q sa H J) :
    ∃ (I : ℕ) (M : ℝ) (hm : 0 ≤ M), 20000600 ≤ I ∧ BudgetSupply Q sa H J I M hm := by
  obtain ⟨B₁, bit⟩ := OrbitPads.bits K Q
  obtain ⟨B₂, job⟩ := OrbitJob.jobs AxisReflection.splitting K
  obtain ⟨L, hL⟩ := lo
  obtain ⟨C,A,hC₀,ha,hC⟩ := seeds
  obtain ⟨M,hm,hM⟩ := fixed_loss Q ha
  let I := max L (D C)
  have hI : 20000600 ≤ I := by
    refine le_trans ?_ (le_max_right L (D C))
    unfold D
    change 200000 + 5 ≤ C at hC₀
    omega
  refine ⟨I,M,hm,hI,?_⟩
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
      (width_nonneg Q (gap d+A)) hF seed.height seed.birth seed.standalone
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

theorem budget_supply (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (sa : ScaleParams)
    (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)) :
    ∃ (I : ℕ) (M : ℝ) (hm : 0 ≤ M), 20000600 ≤ I ∧ BudgetSupply Q sa H J I M hm := by
  have reads : FiniteRead := finiteRead
  have masks : Mask.Law := Mask.law
  have hc : Spread.Construction := Spread.construct AxisReflection.splitting
  have hs : Spread.PulseSaturation := Spread.pulseSaturation Spread.probePropagation
    Spread.depthTransfer Probes.rulebook
  have lo := Spread.lows WingMirror.mirror hc Spread.lowPropagation hs Q hq sa H J
  have hi := budget_localize (budget_raw hc WingMirror.mirror hs Q hq sa H J) AxisReflection.splitting
  exact budget_inputs Q hq sa H J lo hi


/-- Forget just the extra estimate. This retains the same I, M, frames and
lane numbers in the original supply theorem for the comparison. -/
theorem BudgetSupply.original {I : ℕ} {M : ℝ} {hm : 0 ≤ M}
    (h : BudgetSupply Q sa H J I M hm) : Supply Q sa H J I M hm := by
  filter_upwards [h] with s hs r hr
  filter_upwards [hs r hr] with n hn
  refine ⟨hn.1,fun d => ?_⟩
  obtain ⟨pr,w,_,fit,rest⟩ := hn.2 d
  exact ⟨pr,w,fit,rest⟩

#print axioms budget_raw
#print axioms budget_localize
#print axioms budget_inputs
#print axioms budget_supply
#print axioms BudgetSupply.original
end OrbArithmetic.Half
