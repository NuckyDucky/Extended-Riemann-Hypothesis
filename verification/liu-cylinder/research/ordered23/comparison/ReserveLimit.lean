import ReverseBudget
noncomputable section
namespace Orbit23
open Real Filter OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High

theorem ask_mono {ε : ℝ} (ep : 0 < ε) : Monotone (ask ε) := by
  intro a b ab
  unfold ask
  gcongr

theorem ask_bound {ε : ℝ} (ep : 0 < ε) (n : ℕ) (hn : 1 ≤ (n:ℝ)) :
    ask ε n ≤ 2 + 2*log (1+9/ε) + 2*log n := by
  have a : 1 + 9*(n:ℝ)/ε ≤ (1+9/ε)*n := by rw [add_mul,one_mul,div_mul_eq_mul_div]; linarith
  have pn : 0 < (n:ℝ) := one_pos.trans_le hn
  have b := log_le_log (by positivity) a
  rw [log_mul (by positivity) pn.ne'] at b
  unfold ask
  linarith

theorem slow {ε : ℝ} (ep : 0 < ε) {c : ℝ} (hc : 0 < c) (a : ℝ) :
    ∀ᶠ m : ℕ in atTop, ask ε (m^3) + a ≤ c*m := by
  have t := (isLittleO_log_id_atTop.const_mul_left 6).bound (half_pos hc)
  have tm : Tendsto (fun m : ℕ => (m:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [tm.eventually t,tm.eventually (eventually_ge_atTop 1),
    (tm.const_mul_atTop (half_pos hc)).eventually (eventually_ge_atTop (2+2*log (1+9/ε)+a))]
      with m h hm large
  simp only [Real.norm_eq_abs,id_eq,abs_of_nonneg (zero_le_one.trans hm)] at h
  have u := (le_abs_self _).trans h
  have b := ask_bound ep (m^3) (by rw [Nat.cast_pow]; exact one_le_pow₀ hm)
  rw [Nat.cast_pow,log_pow] at b
  push_cast at b
  linarith only [b,u,large]

theorem reserve_small (P : ScaleParams) {ε : ℝ} (ep : 0 < ε)
    {c : ℝ} (hc : 0 < c) (a : ℝ) :
    ∀ᶠ m : ℕ in atTop, a + reserve P ε m ≤ c*m := by
  let r := radius P
  filter_upwards [slow ep hc (a+2),slow ep (div_pos r.inner_pos (by norm_num : (0:ℝ) < 6)) 0] with m h t
  have b : back r ε (m^3) ≤ m := by
    rw [back,Nat.ceil_le,div_le_iff₀ r.inner_pos]
    linarith only [t]
  have d := b.trans (Nat.le_self_pow (by decide : 3 ≠ 0) m)
  have w : back r ε (back r ε (m^3)) ≤ back r ε (m^3) :=
    Nat.ceil_mono (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (ask_mono ep d) (by norm_num)) r.inner_pos.le)
  have v := ask_mono ep (w.trans d)
  change a + (ask ε (back r ε (back r ε (m^3))) + 2) ≤ _
  linarith only [v,h]

#print axioms reserve_small
end Orbit23
