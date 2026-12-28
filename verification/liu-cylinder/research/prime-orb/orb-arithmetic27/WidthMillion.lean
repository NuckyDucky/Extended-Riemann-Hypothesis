import WidthShell

/-! ## The worst cost is within one part per million of one piece per prime -/
noncomputable section
namespace OrbArithmetic.Peak
open Filter Real Finset NumberField
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open OrbArithmetic.Points OrbArithmetic.Sharp OrbArithmetic.Varying
open scoped Classical Topology
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000
set_option linter.concreteInstances false

variable {K : Type} [Field K] [NumberField K] {q : ℕ} {sa : ScaleParams} {s : Scale q sa}

lemma total_top : Tendsto (fun s : Scale q sa => (s.b:ℝ)*s.X) (Scale.large q sa) atTop :=
  Scale.tendsto_b_real.atTop_mul_atTop₀ Scale.tendsto_X

theorem near_optimal (hq : q.Prime) {c : ℝ} (nn : 0 ≤ c) (bound : c < 1-1/(q:ℝ)) :
    ∀ᶠ s : Scale q sa in Scale.large q sa,
      Universal s (span s).card ∧
        ∀ r : ℕ, Universal s r → c*(span s).card < r := by
  have q0 : 0 < (q:ℝ) := by exact_mod_cast hq.pos
  have t := (total_ratio q0).comp (total_top (sa:=sa) (q:=q))
  have pos : Tendsto (fun s : Scale q sa => primeTotal (s.b*s.X)) (Scale.large q sa) atTop :=
    Nat.tendsto_primeCounting.comp (tendsto_nat_floor_atTop.comp total_top)
  filter_upwards [pos.eventually (eventually_gt_atTop 0),
    t.eventually (Iio_mem_nhds (show 1/(q:ℝ) < 1-c by linarith only [bound]))] with s hp r
  have p : 0 < (primeTotal (s.b*s.X):ℝ) := by exact_mod_cast hp
  have small := (div_lt_iff₀ p).mp
    (show (primeTotal (s.b*s.X/q):ℝ)/primeTotal (s.b*s.X) < 1-c from r)
  have card : (primeTotal (s.b*s.X):ℝ) ≤ primeTotal (s.b*s.X/q) + ((shell s).card:ℝ) :=
    by exact_mod_cast shell_total s hq
  have upper : ((span s).card:ℝ) ≤ primeTotal (s.b*s.X) := by exact_mod_cast span_total s
  have mass : c*(span s).card < ((shell s).card:ℝ) := by
    linarith only [small,card,mul_le_mul_of_nonneg_left upper nn]
  have g : 0 < ((shell s).card:ℝ) := lt_of_le_of_lt (by positivity) mass
  have big : 1 ≤ (span s).card := le_trans (show 0 < (shell s).card by exact_mod_cast g)
    (card_le_card (filter_subset _ _))
  constructor
  · simpa only [max_eq_right big] using upper_pieces s hq
  · intro r law
    exact mass.trans_le (by exact_mod_cast lower_pieces hq law)

theorem million (hq : q.Prime) (big : 1000000 ≤ q) :
    ∀ᶠ s : Scale q sa in Scale.large q sa,
      Universal s (span s).card ∧
        ∀ r : ℕ, Universal s r → 999999*(span s).card < 1000000*r := by
  have hn : 1000000 < q := big.lt_of_ne fun h => by
    rw [← h] at hq
    rcases (Nat.dvd_prime hq).mp (by decide : 2 ∣ 1000000) with he|he <;> omega
  have n : (1000000:ℝ) < (q:ℝ) := by exact_mod_cast hn
  have e := one_div_lt_one_div_of_lt (by norm_num : (0:ℝ)<1000000) n
  have b : (999999:ℝ)/1000000 < 1-1/(q:ℝ) := by linarith only [e]
  filter_upwards [near_optimal (sa:=sa) hq (by norm_num) b] with s h
  refine ⟨h.1,fun r law => ?_⟩
  have t : (999999:ℝ)*(span s).card < 1000000*r := by linarith only [h.2 r law]
  exact_mod_cast t

#print axioms near_optimal
#print axioms million
end OrbArithmetic.Peak
