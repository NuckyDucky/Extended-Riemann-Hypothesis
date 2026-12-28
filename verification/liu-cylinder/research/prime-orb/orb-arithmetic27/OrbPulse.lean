import OrbPrecision

/-!
## High pulses with precision prescribed by the remaining digits

The observation width now depends on the distance to the final digit.
Uses the OpenAI math construction, mirror, saturation and raw seed theorems
(Resonance/Integration, revision 0a7d702ba75db81ba09de7600adeefcd637588c1,
Apache-2.0) with a new choice of parameters.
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

open Reflection.Mirror
open private Realization.birth Realization.mirror_error Realization.reveal_lb from
  OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Integration.Realization

structure Seed (Z : ℕ → ℝ → ℝ)
    (Q : DigitPrime K) (H : ColdPrice K) (J : ColdPrice (ZMod Q.q))
    (C : ℕ) {s : Scale Q.q sa} (d : Digit s) (pr : Prec d) (w : ℝ) (F : Profile)
    {E : Type} [Finite E] (V : View Plane E)
    {n : ℕ} (o : Fin n → E → 𝓞 K) : Prop where
  birth : H.center V ≤ J.center V + n * (C * pr.τ^2)
  standalone : Sat Q J C pr.τ F V o
  height (i : Fin n) (e : E) : WidthLE (o i e) w
  bank : ∃ S : SeedBank K n E, S.ValidAt Q.q s.m C (Z s.m S.M) V o

def pulseWidth (Q : DigitPrime K) (x : ℝ) : ℝ := (Q.q:ℝ) * (4 * log x)^4

def HighSeeds (Z : ℕ → ℝ → ℝ)
    (Q : DigitPrime K) (sa : ScaleParams) (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)) :
    Prop :=
  ∃ (C : ℕ) (A : ℝ), 1 ≤ A ∧ ∀ᶠ s in Scale.large Q.q sa,
    ∀ d : Digit s, ¬ d.low → ∃ pr : Prec d, ∀ F : Profile, ApertureProfile F →
      ∀ᶠ n in atTop, ∃ (E : Type) (_ : Finite E) (_ : Nonempty E)
        (V : View Plane E) (o : Fin n → E → 𝓞 K),
        Seed Z Q H J C d pr (pulseWidth Q (gap d+A)) F V o

private lemma bank (Q : DigitPrime K) (hq : 10^6 ≤ Q.q) {s : Scale Q.q sa}
    (d : Digit s) (p : Params Q.q) (hk : p.k = Q.q)
    (fine : p.B ≤ d.R) (prime : (Q.q:ℝ) ≤ log p.B) :
    p.k * log p.B ^ 4 ≤ log s.m ^ exponent := by
    have hq' : (10:ℝ)^6 ≤ Q.q := by exact_mod_cast hq
    have hlog := log_le_log p.B_pos fine
    have hlower : 10 ^ 6 ≤ log d.R := hq'.trans (prime.trans hlog)
    have hupper : log d.R ≤ 100 * log s.m := by
      convert log_le_log d.R_pos d.R_upper using 1
      rw [log_pow]
      norm_num
    have hm : 100 ≤ log s.m := by linarith
    calc
      _ ≤ log d.R ^ 5 := by
          rw [hk]
          refine (mul_le_mul_of_nonneg_right prime (by positivity : 0 ≤ log p.B ^ 4)).trans ?_
          rw [← pow_succ']
          exact pow_le_pow_left₀ (by linarith) hlog _
      _ ≤ (log s.m ^ 2) ^ 5 := by
        refine pow_le_pow_left₀ (by linarith) (hupper.trans ?_) _
        rw [sq]
        exact mul_le_mul_of_nonneg_right hm (by linarith)
      _ ≤ _ := by rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by decide)

private lemma makeSeed (mirror : MirrorBound) (hs : PulseSaturation)
    (H : ColdPrice K) (J : ColdPrice (ZMod Q.q))
    (d : Digit s) (pr : Prec d) {F : Profile} (hf : ApertureProfile F)
    (p : Params Q.q) (hk : p.k = Q.q) (hsec : 1000*(Q.q:ℝ)^2 ≤ p.B)
    (fine : p.B ≤ d.R) (eq : p.B⁻¹ = pr.τ^2)
    (bank_width : p.k * log p.B ^ 4 ≤ log s.m ^ exponent) :
    ∀ᶠ n in atTop, ∀ r : Realization Q p n,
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
  filter_upwards [mirror J.toPrice p.mirrorData] with n hn r
  refine ⟨?_,?_,fun i e => (r.narrow i e).1,
    r.final.seed r.narrow_fst r.narrow_snd bank_width hk size⟩
  · have h := Realization.birth r H J ∅
    simp only [Realization.star_empty,Initial.toll_empty,mul_zero,add_zero] at h
    apply h.trans
    rw [div_eq_mul_inv]
    have h₁ : 1 ≤ p.B := by linarith only [p.B_ge]
    have h₂ : (p.B ^ 120)⁻¹ ≤ p.B⁻¹ := inv_anti₀ p.B_pos (le_self_pow₀ h₁ (by decide))
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (h₂.trans accuracy) (Nat.cast_nonneg _))
  · have hb : (r.reduced ∅).MirrorBudget J :=
      (Realization.mirror_error p n _).trans ((sub_le_sub hn le_rfl).trans (Realization.reveal_lb r J ∅))
    have hsat := hs hsec lower pr.one (r.reduced_pulse ∅) hb hf
    have hh : Sat Q J exponent pr.τ F (r.star ∅) r.o := by
      unfold Sat
      exact le_trans (mul_le_mul_of_nonneg_left (sub_le_sub le_rfl accuracy) (Nat.cast_nonneg _)) hsat
    simpa only [Realization.star_empty] using hh

theorem raw (hc : Construction) (mirror : MirrorBound) (hs : PulseSaturation)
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
  have bw := bank Q hq d p rfl fine prime
  refine ⟨pr,?_⟩
  intro F hf
  filter_upwards [makeSeed mirror hs H J d pr hf p rfl hsec fine eq bw] with n ok
  have hn : Narrow (Initial.input (n := n) Q) (Real.log p.B) :=
    fun l e ↦ ⟨(Initial.width_fst Q l e).mono input, (Initial.width_snd Q l e).mono input⟩
  obtain ⟨T, f, born, setup, ctrl, input, fork, final, narrow, h₁, h₂⟩ :=
    hb p hpb (Initial.start p n) Initial.ctrl (Initial.input Q)
      (Initial.holds_ctrl p n) (Initial.held_input n Q p) hn
  let r : Realization Q p n := ⟨T, f, born, setup, ctrl, input, fork, final, narrow, h₁, h₂⟩
  have h : p.k * log p.B ^ 4 = pulseWidth Q (gap d + A) := by
    change (Q.q:ℝ) * log (x^4) ^ 4 = (Q.q:ℝ) * (4*log x)^4
    rw [log_pow]
    norm_num
  refine ⟨r.T.E,inferInstance,inferInstance,r.T.view,r.o,?_⟩
  rw [← h]
  exact ok r

#print axioms raw
end OrbArithmetic.Thin
