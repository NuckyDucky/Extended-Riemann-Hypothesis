import RayMeet
import RayBoot
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Exists

/-! ## All sharp intervals with constants independent of the right endpoint -/
noncomputable section
namespace OrbArithmetic.Sharp
open Filter Real Finset MeasureTheory
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open scoped Classical Topology
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
set_option linter.concreteInstances false

open Points NumberField

variable {K : Type} [Field K] [NumberField K]
variable {M P : ℕ} {h Z B : ℝ}

def residual (g : Gal(K/ℚ)) (t : ℝ) :=
  cut (ordinary g) t - center K t

lemma residual_sub (g : Gal(K/ℚ)) (x y : ℝ) :
    residual g y - residual g x =
      cut (ordinary g) y - cut (ordinary g) x - center K (y-x) := by
  unfold residual center
  ring

lemma residual_order (g : Gal(K/ℚ)) (a b : ℝ) (ab : a ≤ b) :
    residual g a - residual g b ≤ b-a := by
  have d : (1:ℝ) ≤ Module.finrank ℚ K := by
    exact_mod_cast (show 0 < Module.finrank ℚ K from Module.finrank_pos)
  have e := div_le_self (sub_nonneg.mpr ab) d
  rw [residual_sub,center,show a-b = -(b-a) by ring,neg_div]
  linarith only [cut_mono (ordinary_nonneg g) ab,e]

lemma from_rate (g : Gal(K/ℚ)) (a : ∀ t, windowRate K P h B t)
    (pm : P ≤ M) (b : 1 ≤ B) (bz : B ≤ Z) :
    costs (residual g) M Z h := by
  intro t ht
  have t1 := (beginAt_one M).trans ht
  have e := a t g
  rw [env_large _ t1,inc] at e
  rw [residual_sub,add_sub_cancel_left]
  exact e.trans (mul_le_mul bz (loss_le pm t1) (loss_pos P (zero_lt_one.trans_le t1)).le
    (zero_le_one.trans (b.trans bz)))

def intervalsAt (K : Type) [Field K] [NumberField K] (M : ℕ) (B x : ℝ) : Prop :=
  ∀ y ≥ x, ∀ g : Gal(K/ℚ),
    |cut (ordinary g) y - cut (ordinary g) x - (y-x)/Module.finrank ℚ K| ≤ B * loss M x

variable [IsGalois ℚ K]

theorem all_intervals (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] :
    ∃ (M : ℕ) (B : ℝ), 100 ≤ M ∧ 1 ≤ B ∧
      ∀ x ≥ beginAt M, intervalsAt K M B x := by
  obtain ⟨Q,q⟩ := hasDigitPrimes K 1000000
  obtain ⟨D,d⟩ := hasDigitPrimes K Q.q
  obtain ⟨m,A,mh,a,first⟩ := sharp_window Q q.le
  obtain ⟨n,B,nh,b,second⟩ := sharp_window D (q.trans d).le
  let Z := max A B
  have z := a.trans (le_max_left A B)
  have irr := irrational_logs Q.prime_q D.prime_q d.ne
  refine ⟨max m n,10*Z,mh.trans (le_max_left ..),by unfold Z;linarith only [z],?_⟩
  intro x hx y xy g
  have one := from_rate g first (le_max_left m n) a (le_max_left A B)
  have two := from_rate g second (le_max_right m n) b (le_max_right A B)
  have e := uniform_tail one two (zero_le_one.trans z) (h_one Q q.le) (h_one D (q.trans d).le)
    irr (residual_order g) hx xy
  rw [residual_sub] at e
  exact e

theorem sharp_all (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] :
    ∃ (M : ℕ) (B : ℝ), 100 ≤ M ∧ 1 ≤ B ∧ ∀ᶠ T : ℝ in atTop,
      ∀ a ≥ (0:ℝ), ∀ g : Gal(K/ℚ),
        |inc (ordinary g) T a - a / Module.finrank ℚ K| ≤ B*T^M / exp (T/2) := by
  obtain ⟨M,B,m,b,cap⟩ := all_intervals K
  refine ⟨M,B,m,b,?_⟩
  filter_upwards [eventually_ge_atTop (beginAt M)] with T ht a ha g
  have e := cap T ht (T+a) (le_add_of_nonneg_right ha) g
  rw [add_sub_cancel_left,loss,floorScale,← mul_div_assoc] at e
  exact e

#print axioms residual_order
#print axioms from_rate
#print axioms all_intervals
#print axioms sharp_all
end OrbArithmetic.Sharp
