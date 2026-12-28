import RayWeight

/-! ## Uniform half-open theta and prime counts -/
noncomputable section
namespace OrbArithmetic.Sharp
open Filter Real Finset MeasureTheory
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open scoped Classical Topology
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
set_option linter.concreteInstances false

open Points NumberField

def betweenPrimes (X Y : ℝ) := lower (log Y) \ lower (log X)

variable {X Y : ℝ}

lemma between_iff {p : Prime} (x : 0 < X) (y : 0 < Y) :
    p ∈ betweenPrimes X Y ↔ X ≤ p.val ∧ (p.val:ℝ) < Y := by
  rw [betweenPrimes,Finset.mem_sdiff,mem_lower,mem_lower,loc,not_lt,
      log_le_log_iff x (ppos p),log_lt_log_iff (ppos p) y,and_comm]

lemma between_sum (w : Weight) (x : 0 < X) (xy : X ≤ Y) :
    ∑ p ∈ betweenPrimes X Y, w p = cut w (log Y)-cut w (log X) :=
  sum_sdiff_eq_sub fun _ h => mem_lower.mpr ((mem_lower.mp h).trans_le (log_le_log x xy))

lemma scale_log (y : 0 < Y) : floorScale (log Y) = √Y := by
  rw [floorScale,← log_sqrt y.le,exp_log (sqrt_pos.mpr y)]

def Both (K : Type) [Field K] [NumberField K] (M : ℕ) (C X Y : ℝ) : Prop :=
  ∀ g : Gal(K/ℚ),
    |(∑ p ∈ betweenPrimes X Y, thetaWeight g p) - (Y-X) / Module.finrank ℚ K| ≤ C*√Y*log Y^M ∧
    |(∑ p ∈ betweenPrimes X Y, mass g p) -
      (∫ v in X..Y, 1/log v) / Module.finrank ℚ K| ≤ C*√Y*log Y^(M-1)

lemma both_of_bound {K : Type} [Field K] [NumberField K] {M : ℕ} {B : ℝ}
    (m : 100 ≤ M) (b : 1 ≤ B) (cap : ∀ t ≥ (1:ℝ)/2, intervalsAt K M B t)
    (hx : 2 ≤ X) (xy : X ≤ Y) : Both K M (2*B) X Y := by
  intro g
  have x : 0 < X := by linarith only [hx]
  have y := x.trans_le xy
  have l := log_two.1.trans (log_le_log (by norm_num) hx)
  have up := log_le_log x xy
  have w : Calibrated countFactor countDeriv M (M-1) := by
    simpa only [show M-1+1 = M by omega] using count_calibrated (M-1)
  rw [between_sum _ x xy,between_sum _ x xy]
  have a := (exp_calibrated M).partial_bound cap b l up g
  have c := w.partial_bound cap b l up g
  rw [exp_weight,integral_exp,exp_log y,exp_log x,scale_log y] at a
  rw [count_weight,count_integral l up,exp_log x,exp_log y,scale_log y] at c
  exact ⟨a,c⟩

theorem prime_intervals (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] :
    ∃ (M : ℕ) (C : ℝ), 100 ≤ M ∧ 1 ≤ C ∧ ∀ X ≥ (2:ℝ), ∀ Y ≥ X, Both K M C X Y := by
  obtain ⟨M,B,m,b,cap⟩ := global_intervals K
  exact ⟨M,2*B,m,by linarith only [b],fun _ x _ xy => both_of_bound m b cap x xy⟩

#print axioms between_iff
#print axioms between_sum
#print axioms both_of_bound
#print axioms prime_intervals
end OrbArithmetic.Sharp
