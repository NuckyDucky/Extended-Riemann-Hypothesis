import StripBound
import BridgeDigits

/-!
## A bound on all the large core values at once

The signal order allows the degree, digit prime, and prices to be fixed
before the depth. Each fixed depth yields a uniform statement on the
varying horizon. The digits test follows the local BridgeDigits with
the stronger sampling parameters of Horizon.lower.
-/
noncomputable section
namespace OrbArithmetic.Rungs
open Filter Real NumberField FieldTarget
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High Activation.Extraction Activation.LowSensors
open OrbArithmetic.Windows OrbArithmetic.Points
open PrimeOrb.Strips
open scoped Topology Classical
set_option linter.concreteInstances false
set_option maxRecDepth 6000
set_option maxHeartbeats 1200000
open MeasureTheory

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {Q : DigitPrime K} {sa : ScaleParams}

attribute [local instance] Mask.law LocalData.envelope Sensors.law Gain.law readKnowledge

open Sectors (high tops)

omit [IsGalois ℚ K] in
theorem moving_digits (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) :
    ∃ (C : ℕ) (loss : ℝ), 0 < C ∧ ∀ k : ℕ, ∀ᶠ z in Varying.horizon Q.q,
      Horizon.PriceTest Q z.2 C (Thin.overhead Q k) (k * log Q.q/100 - loss) := by
  obtain ⟨H,i,J,pf,red⟩ := price_pair Q
  obtain ⟨C,L,late⟩ := Horizon.lower Q hq (H.restrict i) J
  refine ⟨C+1,L,Nat.succ_pos _,fun k => ?_⟩
  filter_upwards [late,Horizon.fits Q k] with z h fit
  obtain ⟨n,hn,tests⟩ := h.exists
  have : NeZero n := ⟨hn.ne'⟩
  have hc : (1:ℝ) ≤ (C+1:ℕ) := by exact_mod_cast (Nat.succ_pos C)
  obtain ⟨E,_,_,ι,_,V,a,y,t⟩ := tests (C+1) (Nat.le_succ _) k fit.1
    (fit.2.trans (le_mul_of_one_le_left (sqrt_nonneg _) hc))
  have lo := t.all _ id
  rw [ByDigits.value] at lo
  refine ⟨_,inferInstance,inferInstance,H,i,J,pf,red,E,inferInstance,inferInstance,
    ι,inferInstance,n,inferInstance,V,a,y,t.adm,?_,_,tops Q z.2.m k y,
    fun _ _ eq => funext fun j => congrArg (high Q z.2.m k) (eq j),lo⟩
  simpa only [Radix.limit_eq] using t.small

def line (C : ℕ) (m : ℝ) := (6*(C:ℝ)+10)*log m

theorem test_region {C : ℕ} {E T R W p : ℝ}
    (he : 0 ≤ E) (mode : Plan (Module.finrank ℚ K) R p) (hr : 1 ≤ R)
    (wide : (E+R)*(Module.finrank ℚ K) < W)
    (gap : p < T)
    (test : ∀ᶠ z in Varying.horizon Q.q, Horizon.PriceTest Q z.2 C E T) :
    ∀ᶠ z in Varying.horizon Q.q, line C z.2.m ≤ z.2.b ∧
      Actual K z.2 (line C z.2.m - 2) W := by
  let d := Module.finrank ℚ K
  have hw : 0 < W := lt_of_le_of_lt (mul_nonneg (by linarith) (Nat.cast_nonneg _)) wide
  have hm : Tendsto (fun z : Varying.Scales Q.q => (z.2.m:ℝ)⁻¹)
      (Varying.horizon Q.q) (𝓝 0) := Varying.tm.inv_tendsto_atTop
  have hb : Tendsto (fun z : Varying.Scales Q.q => ((z.2.b:ℝ)^39)⁻¹)
      (Varying.horizon Q.q) (𝓝 0) :=
    ((tendsto_pow_atTop (by decide : 39 ≠ 0)).comp Varying.tb).inv_tendsto_atTop
  have hm2 : Tendsto (fun z : Varying.Scales Q.q => ((z.2.m:ℝ)^2)⁻¹)
      (Varying.horizon Q.q) (𝓝 0) :=
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp Varying.tm).inv_tendsto_atTop
  have tiny := ((hm.add hb).add hm)
  simp only [zero_add] at tiny
  filter_upwards [test,Varying.ready Q (C+1),
    Varying.tl.eventually (eventually_ge_atTop (E+3+log (16000*(W+1)))),
    Varying.power_room 1 (6*(C:ℝ)+10),tiny.eventually (gt_mem_nhds (sub_pos.mpr gap)),
    hm2.eventually (gt_mem_nhds (sub_pos.mpr wide))] with z trial ok huge fits err small
  have mp : 0 < (z.2.m:ℝ) := by exact_mod_cast z.2.m_pos
  have nonneg : 0 ≤ log z.2.m := log_nonneg (by exact_mod_cast z.2.m_pos)
  rw [pow_one] at fits
  refine ⟨fits,region ok he hw mode hr nonneg ?_ ?_ trial ?_⟩
  · rw [one_div]
    exact (lt_sub_iff_add_lt'.mp small)
  · unfold depth line
    push_cast
    linarith only [huge]
  · rw [pow_one,one_div,one_div,exp_neg,exp_log mp]
    exact lt_sub_iff_add_lt.mp err

theorem measured (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) :
    ∃ (C : ℕ) (L : ℝ), 0 < C ∧ ∀ k : ℕ, ∀ R W p : ℝ, Plan (Module.finrank ℚ K) R p → 1 ≤ R →
      (Thin.overhead Q k+R)*(Module.finrank ℚ K) < W →
      p < k * log Q.q/100 - L →
      ∃ B D : ℕ, ∀ {P : ScaleParams} (s : Scale Q.q P), B ≤ s.b →
        (log s.m)^D ≤ s.b → line C s.m ≤ s.b ∧
        Actual K s (line C s.m-2) W ∧
        ∀ g : Gal(K/ℚ), s.Excess g →
          P.c^2 * log s.m ≤ P.c * ⌈P.c*log s.m⌉₊ ∧
          P.c * ⌈P.c*log s.m⌉₊ ≤ P.c * s.H.card ∧
          P.c * s.H.card ≤ s.H.logLength ∧ s.H.logLength < W := by
  obtain ⟨C,L,hc,test⟩ := moving_digits Q hq
  refine ⟨C,L,hc,?_⟩
  intro k R W p mode hr wide gap
  have late := test_region (Thin.overhead_pos Q k).le mode hr wide gap (test k)
  obtain ⟨B,D,h⟩ := Varying.cutoff late
  refine ⟨B,D,fun s hb hD => ?_⟩
  obtain ⟨fit,z⟩ := h s hb hD
  exact ⟨fit,z,z.excess ((sub_le_self _ (by norm_num : (0:ℝ) ≤ 2)).trans fit)⟩

#print axioms moving_digits
#print axioms test_region
#print axioms measured
theorem varying (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) :
    ∃ (C : ℕ) (L : ℝ), 0 < C ∧ ∀ k : ℕ, ∀ R W : ℝ, 1 ≤ R →
      (Thin.overhead Q k+R)*(Module.finrank ℚ K) < W →
      fee (Module.finrank ℚ K) (pick (Module.finrank ℚ K)) R < k * log Q.q/100 - L →
      ∃ B D : ℕ, ∀ {P : ScaleParams} (s : Scale Q.q P), B ≤ s.b →
        (log s.m)^D ≤ s.b → line C s.m ≤ s.b ∧
        Actual K s (line C s.m-2) W ∧
        ∀ g : Gal(K/ℚ), s.Excess g →
          P.c^2 * log s.m ≤ P.c * ⌈P.c*log s.m⌉₊ ∧
          P.c * ⌈P.c*log s.m⌉₊ ≤ P.c * s.H.card ∧
          P.c * s.H.card ≤ s.H.logLength ∧ s.H.logLength < W := by
  obtain ⟨C,L,hc,h⟩ := measured Q hq
  have hd : 0 < (Module.finrank ℚ K:ℝ) := by exact_mod_cast Module.finrank_pos
  exact ⟨C,L,hc,fun k R W => h k R W _ (Plan.single (threshold hd))⟩

theorem swept (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) :
    ∃ (C : ℕ) (L : ℝ), 0 < C ∧ ∀ k : ℕ, ∀ R W : ℝ, 1 ≤ R →
      (Thin.overhead Q k+R)*(Module.finrank ℚ K) < W →
      Sweep.amount (Module.finrank ℚ K) 1 2 R < k * log Q.q/100 - L →
      ∃ B D : ℕ, ∀ {P : ScaleParams} (s : Scale Q.q P), B ≤ s.b →
        (log s.m)^D ≤ s.b → line C s.m ≤ s.b ∧
        Actual K s (line C s.m-2) W ∧
        ∀ g : Gal(K/ℚ), s.Excess g →
          P.c^2 * log s.m ≤ P.c * ⌈P.c*log s.m⌉₊ ∧
          P.c * ⌈P.c*log s.m⌉₊ ≤ P.c * s.H.card ∧
          P.c * s.H.card ≤ s.H.logLength ∧ s.H.logLength < W := by
  obtain ⟨C,L,hc,h⟩ := measured Q hq
  have hd : 0 < (Module.finrank ℚ K:ℝ) := by exact_mod_cast Module.finrank_pos
  have eq : PrimeOrb.Strips.length (Module.finrank ℚ K) 1 / (Module.finrank ℚ K : ℝ) = 2 := by
    rw [PrimeOrb.Strips.length,mul_one,mul_div_cancel_right₀ _ hd.ne']
  refine ⟨C,L,hc,fun k R W => ?_⟩
  have rule := h k R W _ (Plan.moving (by norm_num : (0:ℝ) < 1) Module.finrank_pos le_rfl)
  rw [eq] at rule
  exact rule

#print axioms varying
#print axioms swept
end OrbArithmetic.Rungs
