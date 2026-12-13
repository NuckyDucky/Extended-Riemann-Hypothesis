import Batteries.Tactic.OpenPrivate
import OrbitFits
import OrbitPads
import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Finish
import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Merge
import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.JobTheorem
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Birth.Ops
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Seed.Basic

/-!
# Least clock size at a uniform cylinder cutoff

The Size interface and final batch assembly use OpenAI math,
Clock/Upgrade/Sizing, Clock/Upgrade/Finish and Clock/Digit, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0. The final assembly
is adapted to the optimal size and the signed orbit slots.

Two requirements already force B to dominate log m and its C-th power.
Their rounded maximum suffices at all large scales, uniformly over all
exponents above a fixed positive floor on the regularity coefficient.
-/
namespace FieldTarget.OrbitOptimal
open Filter Real NumberField OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Clock Clock.Upgrade

variable {K : Type} [Field K] [NumberField K] {P : ScaleParams} {Q : DigitPrime K}
  {s : Scale Q.q P} {C : ℕ}

noncomputable def least (C m : ℕ) := ⌈(log m)^(max C 1)⌉₊

theorem minimal (sz : Size Q s C) : least C s.m ≤ sz.B := by
  apply Nat.ceil_le.mpr
  rcases Nat.eq_zero_or_pos C with rfl | hc
  · rw [max_eq_right (by decide : 0 ≤ 1),pow_one]
    exact (log_le_iff_le_exp (by exact_mod_cast s.m_pos)).mpr sz.m_le
  · rw [max_eq_left hc]
    exact sz.width_le

private theorem power (x : ℝ) (hx : 1 ≤ x) (hC : (C:ℝ) ≤ x) :
    (C:ℝ)*x ≤ x^(max C 1) := by
  rcases C with _ | _ | n
  · simp [show 0 ≤ x by linarith]
  · simp
  · exact (mul_le_mul_of_nonneg_right hC (zero_le_one.trans hx)).trans
      (by rw [← sq]; exact pow_le_pow_right₀ hx (by omega))

private theorem fits (C : ℕ) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∀ᶠ B : ℕ in atTop, ∀ {P : ScaleParams} {q : ℕ} (s : Scale q P),
      B ≤ s.b → c₀ ≤ P.c → 1 ≤ log s.m → least C s.m ^ 500 ≤ s.b := by
  let r := max C 1
  let a := 2 / c₀^2
  obtain ⟨X,hX⟩ := eventually_atTop.mp
    (OrbitFits.polylog ((2*a^r)^500) (r*500) one_pos)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop X)]
    with B hb P q s hB hp hm
  have h := hX s.b (hb.trans (Nat.cast_le.mpr hB))
  rw [one_mul, pow_mul, ← mul_pow, mul_assoc, ← mul_pow] at h
  have hu : (least C s.m:ℝ) ≤ 2*(a*log s.b)^r := by
    have hr := pow_le_pow_left₀ (zero_le_one.trans hm) (OrbitFits.log_scale s hc₀ hp) r
    have hl : (least C s.m:ℝ) < (log s.m)^r + 1 :=
      Nat.ceil_lt_add_one (pow_nonneg (zero_le_one.trans hm) r)
    change (log s.m)^r ≤ (a*log s.b)^r at hr
    linarith only [hr,hl,one_le_pow₀ hm (n := r)]
  exact_mod_cast (pow_le_pow_left₀ (Nat.cast_nonneg _) hu 500).trans h

private theorem margin (a y : ℝ) (C : ℕ) (hy : 1 ≤ y)
    (ha : a + log 2 + 1 ≤ y) : a + y^C + log 2 ≤ y^(D C) := by
  have hpow := mul_le_mul_of_nonneg_left (one_le_pow₀ hy (n := C)) (sub_nonneg.mpr hy)
  refine le_trans ?_ (pow_le_pow_right₀ hy (show C+1 ≤ D C by unfold D; omega))
  rw [pow_succ]
  linarith only [ha,hpow]

set_option exponentiation.threshold 500 in
theorem uniform (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (C B₀ : ℕ)
    {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∀ᶠ B : ℕ in atTop, ∀ {P : ScaleParams} (s : Scale Q.q P), B ≤ s.b → c₀ ≤ P.c →
      ∃ sz : Size Q s C, B₀ ≤ sz.B ∧ sz.B = least C s.m ∧ ∀ z : Size Q s C, sz.B ≤ z.B := by
  let T := max (max (1:ℝ) C) (max (max (B₀:ℝ) Q.q) (max Q.C (1 / Q.c)))
  have hlog : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [fits C hc₀,hlog.eventually (eventually_ge_atTop T),
    hlog.eventually (eventually_ge_atTop (exp (Q.C + log 2 + 1)))]
    with B hfits ht hmargin P s hB hp
  have hbm := hB.trans s.b_le_m
  have hl : log B ≤ log s.m := by
    rcases Nat.eq_zero_or_pos B with rfl | hb
    · simpa using log_nonneg (show 1 ≤ (s.m:ℝ) by exact_mod_cast s.m_pos)
    exact log_le_log (by exact_mod_cast hb) (by exact_mod_cast hbm)
  have hT : T ≤ log s.m := ht.trans hl
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hT
  obtain ⟨hm,hC⟩ := max_le_iff.mp h₁
  let b := least C s.m
  have hceil : (log s.m)^(max C 1) ≤ (b:ℝ) := Nat.le_ceil _
  have hmb : log s.m ≤ (b:ℝ) := (le_self_pow₀ hm (by omega : max C 1 ≠ 0)).trans hceil
  obtain ⟨hx,hy⟩ := max_le_iff.mp (h₂.trans hmb)
  obtain ⟨hB₀,hq'⟩ := max_le_iff.mp hx
  obtain ⟨hQ,hc⟩ := max_le_iff.mp hy
  have hb : 0 < (b:ℝ) := zero_lt_one.trans_le (hm.trans hmb)
  have hmp := (show 0 < (s.m:ℝ) by exact_mod_cast s.m_pos)
  have hsize : ∃ sz : Size Q s C, sz.B = b := by
    refine ⟨⟨b,hq,by exact_mod_cast hq',hfits s hB hp hm,
      (log_le_iff_le_exp hmp).mp hmb,?_,?_,hQ,?_,?_⟩,rfl⟩
    · rw [← log_le_iff_le_exp (pow_pos hmp C),log_pow]
      exact (power _ hm hC).trans hceil
    · exact (pow_le_pow_right₀ hm (le_max_left C 1)).trans hceil
    · rw [div_le_iff₀ hb,mul_comm]
      exact (div_le_iff₀ Q.c_pos).mp hc
    · intro d
      refine margin _ _ C d.one_le_log_R ?_
      apply (le_log_iff_exp_le d.R_pos).mpr
      exact (show exp (Q.C + log 2 + 1) ≤ log s.m from hmargin.trans hl).trans
        ((le_add_of_nonneg_left zero_le_one).trans
          ((le_self_pow₀ (le_add_of_nonneg_right (zero_le_one.trans hm)) (by decide : 20 ≠ 0)).trans
            d.R_lower))
  obtain ⟨sz,hsz⟩ := hsize
  exact ⟨sz,hsz.symm ▸ (show B₀ ≤ b by exact_mod_cast hB₀),hsz,
    fun z => hsz.trans_le (minimal z)⟩

open Birth Resonance
open private HasDigit HasDigit.mono walls Batch.finish from
  OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Finish

theorem digit [FiniteRead] (split : Fan.SplittingThm) (pulse : Resonance.PulseTheorem)
    (Q : DigitPrime K) (hq : 1000000 ≤ Q.q)
    (sa : ScaleParams) (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)) :
    HasDigitCircuits Q sa H J := by
  obtain ⟨lo,seeds⟩ := pulse Q hq sa H J
  obtain ⟨B₁, bit⟩ := OrbitPads.bits K Q
  obtain ⟨B₂, job⟩ := Clock.jobThm split K
  obtain ⟨L, hL⟩ := lo
  obtain ⟨C, hC⟩ := seeds
  refine ⟨max L (D C), ?_⟩
  filter_upwards [hL, hC, Scale.tendsto_b.eventually (uniform Q hq C (max B₁ B₂) sa.c_pos)]
    with s lows highs sz0
  obtain ⟨sz, large, _, _⟩ := sz0 s le_rfl le_rfl
  obtain ⟨lb₁, lb₂⟩ := max_le_iff.mp large
  intro d F hF
  change ∀ᶠ n in Filter.atTop, HasDigit Q H J (max L (D C)) d F n
  by_cases hd : d.low
  · exact (lows d F hd hF).mono fun _ h => HasDigit.mono h (le_max_left _ _)
  refine (highs d hd F hF).mono fun n seed => HasDigit.mono ?_ (le_max_right _ _)
  obtain ⟨E, _, _, V, o, seed⟩ := seed
  obtain ⟨bank, valid⟩ := seed.bank
  -- Choose clock parameters, instantiate the bit theorem.
  let p := sz.params valid.M_lower valid.M_upper
  have small : p.B ^ 500 ≤ s.b := by
    rw [show p.B = sz.B from rfl]
    exact sz.B_small
  obtain ⟨bits⟩ := bit p lb₁ rfl C s.b small s.b_le_m valid.M_upper
    E V n bank.X valid.card_X bank.x bank.Ux
    (fun a j e => (valid.width_x a j e).mono sz.width_le)
    valid.holds_x (walls valid)
  let b : Batch Q s C n := ⟨sz, State.mk E V, bank, o, valid, bits⟩
  exact Batch.finish b (job p lb₂) d hd hF seed.height seed.birth seed.standalone

end FieldTarget.OrbitOptimal

#print axioms FieldTarget.OrbitOptimal.minimal
#print axioms FieldTarget.OrbitOptimal.uniform
#print axioms FieldTarget.OrbitOptimal.digit
