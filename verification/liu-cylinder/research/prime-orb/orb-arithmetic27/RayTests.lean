import RayPeriod

/-! ## A pair of nonnegative tests for every signed array -/
noncomputable section
namespace OrbArithmetic.Sharp
open Filter Real Finset MeasureTheory
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open scoped Classical Topology
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
set_option linter.concreteInstances false

structure BaseTest (h T R c : ℝ) (B : ℝ → ℝ) : Prop where
  pos : 0 < c
  small : c ≤ 1/2
  nonneg : ∀ v, 0 ≤ B v
  inner : ∀ v ∈ Set.Icc (0:ℝ) (2*R), 3*c ≤ B v
  period : ∀ v : ℝ, ∀ S : Finset ℤ, ∑ k ∈ S, B (v+k*h) ≤ 1
  outer : ∀ v, B v ≠ 0 → |v| ≤ radius T
  slope : ∀ v y, B v ≤ B y + |v-y|/2

variable {n : ℕ} {C : Finset Cell} {h T R c α : ℝ} {B : ℝ → ℝ}

def probe (B : ℝ → ℝ) (n : ℕ) (h α : ℝ) (σ : Signs C) (v : ℝ) :=
  (B v + α*pulse n h σ v)/(1+α*sgn σ none)

lemma price_pos (p : BaseTest h T R c B) (a : |α| = c) (σ : Signs C) :
    1/2 ≤ 1+α*sgn σ none := by
  have hb : |α*sgn σ none| ≤ 1/2 := by rw [abs_mul,sgn_abs,a,mul_one];exact p.small
  linarith only [(abs_le.mp hb).1]

lemma jump_count (s : Late h T) (q : Depth T n) (t : Tree n 0 R C) :
    ((jumps C h).card:ℝ) ≤ T^2*floorScale T := by
  have count : ((jumps C h).card:ℝ) ≤ 2+4*(C.card:ℝ) := by exact_mod_cast jump_bound
  have pow : (C.card:ℝ)+1 ≤ (2:ℝ)^n*2 := by rw [← pow_succ]; exact_mod_cast t.count
  have sz : (16:ℝ) ≤ T^2 := by nlinarith only [s.ht]
  refine le_trans (b := 16*floorScale T) ?_ (mul_le_mul_of_nonneg_right sz (scale_pos _).le)
  linarith only [count,pow,q.cost]

namespace BaseTest

variable (p : BaseTest h T R c B) (t : Tree n 0 R C) (s : Late h T)
    (hr : h ≤ R) (a : |α| = c) (σ : Signs C)
include p t s hr a

lemma probe_nonneg (v : ℝ) : 0 ≤ probe B n h α σ v := by
  apply div_nonneg _ (le_trans (by norm_num) (price_pos p a σ))
  by_cases hv : 0 ≤ v ∧ v ≤ 2*R
  · have lo := p.inner v hv
    have b : |α*pulse n h σ v| ≤ c*3 := by
      rw [abs_mul,a]; exact mul_le_mul_of_nonneg_left (t.pulse_size σ h v) p.pos.le
    linarith only [lo,(abs_le.mp b).1]
  · rw [t.pulse_out σ hr s.sh hv,mul_zero,add_zero]
    exact p.nonneg v

lemma probe_period (v : ℝ) (S : Finset ℤ) :
    ∑ k ∈ S, probe B n h α σ (v+k*h) ≤ 1 := by
  obtain ⟨A,sub,eq⟩ := pulse_sum t s.sh σ v S
  refine (sum_le_sum_of_subset_of_nonneg sub (fun k _ _ => p.probe_nonneg t s hr a σ _)).trans ?_
  have den := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (price_pos p a σ)
  unfold probe
  rw [← sum_div,div_le_iff₀ den,one_mul,sum_add_distrib,← mul_sum,eq]
  exact add_le_add (p.period v A) le_rfl

lemma short (r : R ≤ log T) (q : Depth T n) : ShortTest h T (probe B n h α σ) := by
  refine ⟨jumps C h,jump_count s q t,?_,fun v => p.probe_period t s hr a σ v _,?_,?_⟩
  · intro v
    refine ⟨p.probe_nonneg t s hr a σ _,?_⟩
    simpa using p.probe_period t s hr a σ v {0}
  · intro v hv
    by_cases b : B v = 0
    · by_cases y : 0 ≤ v ∧ v ≤ 2*R
      · rw [abs_of_nonneg y.1,radius]
        linarith only [y.2,r,s.log0]
      · exact False.elim (hv (by simp only [probe,b,t.pulse_out σ hr s.sh y,mul_zero,add_zero,zero_div]))
    · exact p.outer v b
  intro v w δ le good
  have den := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (price_pos p a σ)
  have pay := mul_le_mul_of_nonneg_left (price_pos p a σ) ((abs_nonneg _).trans le)
  rw [probe,probe,pulse_eq n σ le good,← sub_le_iff_le_add',← sub_div,div_le_iff₀ den]
  linarith only [p.slope v w,le,pay]

end BaseTest

#print axioms jump_count
#print axioms BaseTest.probe_period
#print axioms BaseTest.short
end OrbArithmetic.Sharp
