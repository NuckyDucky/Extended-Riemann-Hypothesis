import ArcHorizon

/-! ## Clock sizes and low digit widths with variable J and c
Adapted from OrbitOptimal and OrbitFits. Replace log m ≤ 2 log b / c₀² by
room in b for the specific powers of log m used in each proof. -/
noncomputable section
namespace OrbArithmetic.Varying
open FieldTarget Filter NumberField Real
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes DigitSum Resonance Birth
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OrbArithmetic.Thin
set_option maxHeartbeats 950000
set_option maxRecDepth 5000
set_option linter.concreteInstances false
variable {K : Type} [Field K] [NumberField K] {sa : ScaleParams} {q : ℕ}
variable {Q : DigitPrime K} {s : Scale Q.q sa} {H : ColdPrice K} {J : ColdPrice (ZMod Q.q)}
open Clock Clock.Upgrade OrbitOptimal
open private power margin from OrbitOptimal

set_option exponentiation.threshold 500 in
lemma clock_room (C : ℕ) : ∀ᶠ z in horizon q, least C z.2.m ^ 500 ≤ z.2.b := by
  let r := max C 1
  filter_upwards [power_room (r*500) (2^500),tl.eventually (eventually_ge_atTop 1)]
    with z h hm
  change 1 ≤ log z.2.m at hm
  have hceil : (least C z.2.m:ℝ) ≤ 2*(log z.2.m)^r := by
    have hl : (least C z.2.m:ℝ) < (log z.2.m)^r + 1 :=
      Nat.ceil_lt_add_one (pow_nonneg (zero_le_one.trans hm) r)
    linarith only [hl,one_le_pow₀ hm (n := r)]
  rw [pow_mul,← mul_pow] at h
  exact_mod_cast (pow_le_pow_left₀ (Nat.cast_nonneg _) hceil 500).trans h

set_option exponentiation.threshold 500 in
theorem clock (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (C B₀ : ℕ) :
    ∀ᶠ z in horizon Q.q, let s := z.2
    ∃ sz : Size Q s C, B₀ ≤ sz.B ∧ sz.B = least C s.m ∧ ∀ v : Size Q s C, sz.B ≤ v.B := by
  let T := max (max (1:ℝ) C) (max (max (B₀:ℝ) Q.q) (max Q.C (1 / Q.c)))
  filter_upwards [clock_room C,tl.eventually (eventually_ge_atTop T),
    tl.eventually (eventually_ge_atTop (exp (Q.C + log 2 + 1)))]
    with z hfits ht hmargin
  let s := z.2
  have hT : T ≤ log s.m := ht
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
    refine ⟨⟨b,hq,by exact_mod_cast hq',hfits,
      (log_le_iff_le_exp hmp).mp hmb,?_,?_,hQ,?_,?_⟩,rfl⟩
    · rw [← log_le_iff_le_exp (pow_pos hmp C),log_pow]
      exact (power _ hm hC).trans hceil
    · exact (pow_le_pow_right₀ hm (le_max_left C 1)).trans hceil
    · rw [div_le_iff₀ hb,mul_comm]
      exact (div_le_iff₀ Q.c_pos).mp hc
    · intro d
      refine margin _ _ C d.one_le_log_R ?_
      apply (le_log_iff_exp_le d.R_pos).mpr
      exact (show exp (Q.C + log 2 + 1) ≤ log s.m from hmargin).trans
        ((le_add_of_nonneg_left zero_le_one).trans
          ((le_self_pow₀ (le_add_of_nonneg_right (zero_le_one.trans hm)) (by decide : 20 ≠ 0)).trans
            d.R_lower))
  obtain ⟨sz,hsz⟩ := hsize
  exact ⟨sz,hsz.symm ▸ (show B₀ ≤ b by exact_mod_cast hB₀),hsz,
    fun z => hsz.trans_le (minimal z)⟩

theorem low_width (Q : DigitPrime K) (D : ℕ) :
    ∀ᶠ z in horizon Q.q, let s := z.2
    ∀ d : Digit s, d.low →
      s.m * (log d.R)^D + log (((s.N:ℝ)-d.j)^2) ≤ Q.c * (s.N-d.j:ℝ) := by
  have hc := Q.c_pos
  filter_upwards [tb.eventually (eventually_ge_atTop (14/Q.c)),power_room D (100^D)]
    with z hb' hx s d hd
  have hb0 : 1 ≤ (s.b:ℝ) := by exact_mod_cast s.b_pos
  have hm : 1 ≤ (s.m:ℝ) := by exact_mod_cast s.m_pos
  have hlog : (log d.R)^D ≤ (s.b:ℝ) := by
    rw [d.R_low hd,log_pow,mul_pow]
    push_cast
    exact hx
  have hd' : 2 * (d.j:ℝ) < s.N := by exact_mod_cast hd
  have hk : 0 < (s.N:ℝ) - d.j := sub_pos.mpr (by exact_mod_cast d.lt)
  have hlog' : log (((s.N:ℝ)-d.j)^2) ≤ 6 * s.m := by
    have h := log_le_log hk ((sub_le_self _ (Nat.cast_nonneg _)).trans s.N_le)
    rw [log_pow] at h ⊢
    push_cast at h ⊢
    linarith only [h, log_le_self (zero_le_one.trans hm)]
  change 14/Q.c ≤ (s.b:ℝ) at hb'
  have hcrit := (div_le_iff₀ hc).mp hb'
  have hroom := mul_le_mul_of_nonneg_right hcrit
    (show 0 ≤ (s.m:ℝ)*s.b by positivity)
  have hlim := mul_lt_mul_of_pos_left hd' hc
  rw [Scale.N,Nat.cast_mul,Nat.cast_pow] at hlim hlog' ⊢
  linarith only [hlim,hroom,hlog',mul_le_mul_of_nonneg_left hlog (zero_le_one.trans hm),
    mul_le_mul_of_nonneg_left hb0 (zero_le_one.trans hm)]

lemma fits_fixed (Q : DigitPrime K) (b : ℕ) {M : ℝ} (hm : 0 ≤ M) :
    ∀ᶠ z in horizon Q.q, let s := z.2
     outWidth (fixed b M hm) Q s.m ≤
      widthAt (fixed b M hm) Q s s.m := by
  filter_upwards [(tm.atTop_mul_const Q.c_pos).eventually
    (eventually_ge_atTop (overhead Q b))] with z hs s
  have hN : 2 * (s.m:ℝ) ≤ s.N := by
    rw [Scale.N,Nat.cast_mul,Nat.cast_pow,mul_comm]
    exact mul_le_mul_of_nonneg_left
      (by nlinarith only [show 2 ≤ (s.b:ℝ) by exact_mod_cast s.b_ge]) (Nat.cast_nonneg _)
  rw [out_fixed]
  change _ ≤ s.N * Q.c + M + credit s.N s.m
  linarith only [hs,mul_le_mul_of_nonneg_right hN Q.c_pos.le,hm,credit_nonneg s.m_le_N]

#print axioms clock
#print axioms low_width
#print axioms fits_fixed
end OrbArithmetic.Varying
