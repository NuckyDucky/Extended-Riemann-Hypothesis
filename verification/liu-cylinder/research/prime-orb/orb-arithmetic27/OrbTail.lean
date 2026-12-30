import OrbitFits
import OrbGrowth
import OrbSelection

/-!
## Tail allowance that retains digit precision

Use the two regimes of FullDigit and the summable credit from DigitSum.
For k ≤ log m we keep the largest logarithmic precision on this short
range. For k above it, charge the whole amount to the remaining depth.
-/
noncomputable section
namespace OrbArithmetic.Windows
set_option maxRecDepth 5000
set_option maxHeartbeats 950000
open Real Filter Topology NumberField FieldTarget
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High DigitSum
open FieldTarget.AxisGrowth (Base)
open private tlog from OrbitSchedule
variable {q d : ℕ} {P : ScaleParams}

/-- A nonnegative fixed power of log log m plus the cost of summing. -/
def tail (D : ℕ) (m : ℕ) : ℝ :=
  (40 * max 0 (log (log m)))^D + 2 * max 0 (log (log m))

theorem tail_nonneg (D m : ℕ) : 0 ≤ tail D m := by
  unfold tail
  positivity

theorem tail_floor (D m : ℕ) : 2*log (log m) ≤ tail D m := by
  exact le_add_of_nonneg_of_le (by positivity) (mul_le_mul_of_nonneg_left
    (le_max_right _ _) (by norm_num))

lemma log_depth {a b : ℝ} (ha : 2 ≤ a) (hb : 1 ≤ b) (hc : b ≤ a) :
    0 ≤ log ((b+a)^20) ∧ log ((b+a)^20) ≤ 40 * log a ∧ log (b^2) ≤ 2 * log a := by
  have hp := zero_lt_one.trans_le hb
  have hx := hp.trans_le hc
  have h : b+a ≤ a^2 := by nlinarith
  have h1 := log_le_log (show 0 < b+a by positivity) h
  rw [log_pow] at h1
  rw [log_pow,log_pow]
  push_cast at h1 ⊢
  exact ⟨mul_nonneg (by norm_num) (log_nonneg (by linarith)),by linarith,
    mul_le_mul_of_nonneg_left (log_le_log hp hc) (by norm_num)⟩

theorem high_tail (D : ℕ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ m : ℕ in atTop, ∀ k : ℝ, 1 ≤ k →
    (log ((k + log m)^20))^D + log (k^2) ≤ a*k + tail D m := by
  obtain ⟨x,hx⟩ := eventually_atTop.mp ((OrbitFits.polylog (40^D) D (half_pos ha)).and
    (OrbitFits.polylog 2 1 (half_pos ha)))
  filter_upwards [(tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (max 2 x))] with m hm k hk
  obtain ⟨h2,hx'⟩ := max_le_iff.mp (show max 2 x ≤ log m from hm)
  have h1 : 1 ≤ log m := one_le_two.trans h2
  have hl := log_nonneg h1
  rcases le_total k (log m) with h|h
  · obtain ⟨hn,hu,hv⟩ := log_depth h2 hk h
    unfold tail
    rw [max_eq_right hl]
    exact le_add_of_nonneg_of_le (mul_nonneg ha.le (zero_le_one.trans hk))
      (add_le_add (pow_le_pow_left₀ hn hu _) hv)
  · obtain ⟨hn,hu,_⟩ := log_depth (h2.trans h) h1 h
    obtain ⟨hD,hb⟩ := hx k (hx'.trans h)
    rw [← mul_pow] at hD
    rw [pow_one] at hb
    rw [add_comm k,log_pow k 2]
    push_cast
    exact (add_le_add (pow_le_pow_left₀ hn hu D) le_rfl).trans
      ((show (40 * log k)^D + 2 * log k ≤ a*k by linarith only [hD,hb]).trans
        (le_add_of_nonneg_right (tail_nonneg D m)))

lemma tail_small (D : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, tail D m ≤ ε * √(log m) := by
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hs := tendsto_sqrt_atTop.comp ht
  filter_upwards [ht.eventually (eventually_ge_atTop 1),
    hs.eventually (OrbitFits.polylog (80^D) D (half_pos he)),
    hs.eventually (OrbitFits.polylog 4 1 (half_pos he))] with m hm hD h1
  have hl : 1 ≤ log m := hm
  change (80:ℝ)^D * (log (√(log m)))^D ≤ ε/2 * √(log m) at hD
  change 4 * (log (√(log m)))^1 ≤ ε/2 * √(log m) at h1
  rw [← mul_pow,log_sqrt (zero_le_one.trans hl),
    show 80*(log (log m)/2) = 40*log (log m) by ring] at hD
  rw [pow_one,log_sqrt (zero_le_one.trans hl)] at h1
  unfold tail
  rw [max_eq_right (log_nonneg hl)]
  linarith only [hD,h1]

lemma tail_large (D : ℕ) : Tendsto (tail D) atTop atTop := by
  have h := tendsto_log_atTop.comp
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  exact tendsto_atTop_mono (tail_floor D) (h.const_mul_atTop (by norm_num : (0:ℝ) < 2))

theorem fits_time (D : ℕ) :
    ∀ᶠ s in Scale.large q P, 1 ≤ tail D s.m ∧ tail D s.m ≤ log s.m := by
  filter_upwards [Scale.tendsto_m.eventually ((tail_large D).eventually
    (eventually_ge_atTop 1)), Scale.tendsto_m.eventually (tail_small D one_pos),
    tlog.eventually (eventually_ge_atTop 1)] with s h1 hs hl
  rw [one_mul] at hs
  exact ⟨h1,hs.trans (sqrt_le_self_iff.mpr (.inr hl))⟩

theorem cost_small (D : ℕ) (a : ℝ) (ha : 0 ≤ a) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ s in Scale.large q P,
      1/(s.b:ℝ)^39 + a*(log s.m*exp (-tail D s.m)) + 9/s.m ≤ δ := by
  have hseed : Tendsto (fun s => 1/(s.b:ℝ)^39) (Scale.large q P) (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 39 ≠ 0)).comp
      Scale.tendsto_b_real)
  have htail : Tendsto (fun s => 9/(s.m:ℝ)) (Scale.large q P) (𝓝 0) :=
    tendsto_const_nhds.div_atTop Scale.tendsto_m_real
  have hmid : Tendsto (fun s => a/log s.m) (Scale.large q P) (𝓝 0) :=
    tendsto_const_nhds.div_atTop tlog
  have hd : 0 < δ/3 := by positivity
  filter_upwards [tlog.eventually (eventually_gt_atTop 0),hseed.eventually (ge_mem_nhds hd),
    hmid.eventually (ge_mem_nhds hd),htail.eventually (ge_mem_nhds hd)] with s hl hi hm he
  have hp : 0 < log s.m := hl
  have h : a * (log s.m * exp (-tail D s.m)) ≤ a / log s.m := by
    calc
      _ ≤ a * (log s.m * exp (-(2*log (log s.m)))) := by
        gcongr
        exact tail_floor D s.m
      _ = _ := by
        rw [exp_neg,two_mul,exp_add,exp_log hp]
        field_simp
  linarith only [hi,hm,he,h]

theorem supply_local (D : ℕ) {E W : ℝ} (he : 0 ≤ E) (hw : 0 ≤ W)
    (hd : 0 < d) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ s in Scale.large q P, ∀ {wa wb : Nat.Primes → ℝ} {C : ℝ},
      Base s d wa → Density d wb →
      C * √(log s.m) ≤ E*tail D s.m →
      Cluster s d wa ((E+2*(W+1))*tail D s.m) (W*tail D s.m) (firstCount P d E*tail D s.m) →
      PriceBand s d wa wb C δ := by
  obtain ⟨ha,hb⟩ := counts P hd he
  have hfee : 0 ≤ 8*(firstCount P d E+1) + 9*(secondCount P d E+1) := by positivity
  filter_upwards [fits_time D, cost_small D _ hfee hδ] with s ht hcost
  intro wa wb C hbase hden hh hot cost step
  obtain ⟨hist,B,hB,hback,hpaid⟩ := grow_local s hd hbase hden he ht.1 ht.2 hw hh hot step
  exact ⟨hist,B,hB,hback,hpaid.trans (add_le_add_right hcost _)⟩

#print axioms high_tail
#print axioms tail_small
#print axioms supply_local
end OrbArithmetic.Windows
