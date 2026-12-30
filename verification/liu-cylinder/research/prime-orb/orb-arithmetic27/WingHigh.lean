import WingExtract
import WingRealize
import WingPrec
import OrbPulse

/-! ## Fitting focused high digits to one window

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
structure Seed (Z : ℕ → ℝ → ℝ)
    (Q : DigitPrime K) (H : ColdPrice K) (J : ColdPrice (ZMod Q.q))
    (C : ℕ) {s : Scale Q.q sa} (d : Digit s) (pr : Prec d) (w : ℝ) (F : Profile)
    {E : Type} [Finite E] (V : View Plane E)
    {n : ℕ} (o : Fin n → E → 𝓞 K) : Prop where
  birth : H.center V ≤ J.center V + n * (C * pr.τ^2)
  standalone : Sat Q J C pr.τ F V o
  height (i : Fin n) (e : E) : WidthLE (o i e) w
  bank : ∃ S : SeedBank K n E, S.ValidAt Q.q s.m C (Z s.m S.M) V o

def HighSeeds (Z : ℕ → ℝ → ℝ)
    (Q : DigitPrime K) (sa : ScaleParams) (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)) :
    Prop :=
  ∃ (C : ℕ) (A : ℝ), 1 ≤ A ∧ ∀ᶠ s in Scale.large Q.q sa,
    ∀ d : Digit s, ¬ d.low → ∃ pr : Prec d, ∀ F : Profile, Window s F →
      ∀ᶠ n in atTop, ∃ (E : Type) (_ : Finite E) (_ : Nonempty E)
        (V : View Plane E) (o : Fin n → E → 𝓞 K),
        Seed Z Q H J C d pr (pulseWidth Q (gap d+A)) F V o
private lemma makeSeed (mirror : Reflection.Wing.Bound) (hs : Spread.PulseSaturation)
    (H : ColdPrice K) (J : ColdPrice (ZMod Q.q))
    (d : Digit s) (pr : Prec d) {F : Profile} (hf : Window s F)
    (p : Params Q.q) (hk : p.k = Q.q) (hsec : 1000*(Q.q:ℝ)^2 ≤ p.B)
    (fine : p.B ≤ d.R) (eq : p.B⁻¹ = pr.τ^2)
    (bank_width : p.k * log p.B ^ 4 ≤ log s.m ^ exponent) :
    ∀ᶠ n in atTop, ∀ r : Spread.Realization Q p n,
      Seed SeedBank.rawZ Q H J exponent d pr (p.k*log p.B^4) F r.T.view r.o := by
  have accuracy : p.B⁻¹ ≤ (exponent:ℝ) * pr.τ^2 := by
    rw [eq]
    exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast exponent_pos)
  have lower : p.B⁻¹ ≤ pr.τ := by
    rw [eq]
    exact pow_le_of_le_one pr.pos.le pr.one (by decide)
  have size : p.B ^ 2000 ≤ (s.m : ℝ) ^ exponent := by
    rw [show exponent = 100 * 2000 from rfl,pow_mul]
    exact pow_le_pow_left₀ p.B_pos.le (fine.trans d.R_upper) _
  filter_upwards [Spread.Realization.success H J mirror hs hsec] with n hn r
  obtain ⟨hb,hr⟩ := hn r ∅
  refine ⟨?_,?_,fun i e => (r.narrow i e).1,
    r.final.seed r.narrow_fst r.narrow_snd bank_width hk size⟩
  · simp only [Spread.Realization.star_empty, Spread.Entry.toll_empty, mul_zero, add_zero] at hb
    exact hb.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left accuracy (Nat.cast_nonneg _)))
  · have hsat := hr lower pr.one (hf.serves p (fine.trans d.R_upper))
    rw [Spread.Realization.star_empty] at hsat
    exact le_trans (mul_le_mul_of_nonneg_left (sub_le_sub le_rfl accuracy) (Nat.cast_nonneg _)) hsat

theorem raw (hc : Spread.Construction) (mirror : Reflection.Wing.Bound) (hs : Spread.PulseSaturation)
    (Q : DigitPrime K) (hq : 10^6 ≤ Q.q) (sa : ScaleParams)
    (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)) :
    HighSeeds SeedBank.rawZ Q sa H J := by
  obtain ⟨b, hb⟩ := hc K
  let A := max 1 (max b (max (exp (Initial.height Q)) (max (exp Q.q) (1000*(Q.q:ℝ)^2))))
  have ha : 1 ≤ A := by exact le_max_left ..
  refine ⟨exponent,A,ha,?_⟩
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
  refine ⟨pr,?_⟩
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

#print axioms raw
#print axioms localize
end OrbArithmetic.Half
