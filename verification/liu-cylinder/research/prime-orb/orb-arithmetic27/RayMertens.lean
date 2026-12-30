import RayExtend
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.MetricSpace.Cauchy

/-! ## A constant term with the same square root remainder -/
noncomputable section
namespace OrbArithmetic.Sharp
open Filter Real Finset MeasureTheory
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open scoped Classical Topology
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
set_option linter.concreteInstances false

open NumberField Points

lemma loss_zero (M : ℕ) : Tendsto (loss M) atTop (𝓝 0) := by
  have a := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (M:ℝ) (1/2) (by norm_num)
  refine a.congr (fun t => ?_)
  rw [Real.rpow_natCast,show -(1/2)*t = -(t/2) by ring,exp_neg,loss,floorScale,div_eq_mul_inv (t^M)]

lemma residual_limit {K : Type} [Field K] [NumberField K] {M : ℕ} {C : ℝ}
    (cap : ∀ x ≥ (1:ℝ)/2, intervalsAt K M C x) (g : Gal(K/ℚ)) :
    ∃ L : ℝ, Tendsto (residual g) atTop (𝓝 L) ∧
      ∀ x ≥ (1:ℝ)/2, |residual g x-L| ≤ C * loss M x := by
  have e : Tendsto (fun x => C*loss M x) atTop (𝓝 0) :=
    by simpa using (loss_zero M).const_mul C
  have eq (x y : ℝ) (hx : 1/2 ≤ x) (le : x ≤ y) :
      |residual g y-residual g x| ≤ C*loss M x := by
    rw [residual_sub];exact cap x hx y le g
  have ca : CauchySeq (residual g) := by
    rw [Metric.cauchySeq_iff']
    intro ε pos
    obtain ⟨x,hx,h⟩ := ((eventually_ge_atTop ((1:ℝ)/2)).and (e.eventually (gt_mem_nhds pos))).exists
    exact ⟨x,fun y le => by rw [Real.dist_eq];exact (eq x y hx le).trans_lt h⟩
  obtain ⟨L,hl⟩ := cauchySeq_tendsto_of_complete ca
  refine ⟨L,hl,fun x hx => ?_⟩
  rw [abs_sub_comm]
  refine le_of_tendsto ((hl.sub_const (residual g x)).abs) ?_
  filter_upwards [eventually_ge_atTop x] with y xy
  exact eq x y hx xy

theorem mertens (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] :
    ∃ (M : ℕ) (C : ℝ), 100 ≤ M ∧ 1 ≤ C ∧ ∀ g : Gal(K/ℚ), ∃ L : ℝ,
      Tendsto (residual g) atTop (𝓝 L) ∧
      ∀ x ≥ (1:ℝ)/2, |cut (ordinary g) x - x / Module.finrank ℚ K - L| ≤ C*x^M/exp (x/2) := by
  obtain ⟨M,C,m,c,cap⟩ := global_intervals K
  refine ⟨M,C,m,c,fun g => ?_⟩
  obtain ⟨L,hl,a⟩ := residual_limit cap g
  exact ⟨L,hl,fun x hx => by simpa only [residual,center,loss,floorScale,mul_div_assoc] using a x hx⟩

#print axioms loss_zero
#print axioms residual_limit
#print axioms mertens
end OrbArithmetic.Sharp
