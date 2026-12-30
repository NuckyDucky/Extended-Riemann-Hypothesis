import SexticPrice
import TwoRates
/- Compare the two upper budgets at the very same pool of N installed centers.
   The input is a single paired step as produced by Orbit23.price.
   All costs below are returned to the original n-lane normalization. -/
noncomputable section
namespace Orbit23
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Activation
open OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
open NumberField Primes OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

open Filter Real FieldTarget AggregateReceiver SuperZetaResearch.Discriminant23SplitMass
local notation "K" => Discriminant23GaloisField

theorem payback {q : ℕ} {P : ScaleParams} (s : Scale q P)
    {cap C G : ℝ} {stage stage' : Stage} {hist : Hist} {centers : Finset ℝ}
    (hp : Pool (radius P) cap stage hist centers) (hcap : exp cap < 1 / s.b)
    (cheb : Chebotarev K) {cost : Hist → ℝ}
    (step : Step s (derivedAverage K) (extra K) (height s (Module.finrank ℚ K) C) cost)
    (next : stage.CanBack stage') (hg : 2 ≤ G)
    (base : C * √(log s.m) + G + 2 ≤ (radius P).inner * centers.card / 6)
    (large : 12 * log 2 < (radius P).inner * centers.card) :
    ∀ t : Hist, hist.flatten ⊆ t.flatten →
      ∀ᶠ z : ℝ in atBot, 2*cost ([⟨stage',z⟩] :: t) < 2*cost t + 9*exp (-G/2) := by
  have dense : Density (Module.finrank ℚ K) (derivedAverage K) := by
    obtain ⟨g,e⟩ := Price23.oneTurn
    rw [e]
    exact fun B _ h => cheb.band g B h
  let L := (radius P).inner * centers.card
  have lp : 0 ≤ L := mul_nonneg (radius P).inner_pos.le (Nat.cast_nonneg _)
  have grow := propagate s hp hcap Module.finrank_pos dense (boost_density cheb) step next
    (show 2 ≤ G+L/6 by linarith)
    (by norm_num; unfold L; linarith only [base])
  intro t ht
  filter_upwards [grow t ht] with z hz
  have better : 2*(9*exp (-(G+L/6)/2)) < 9*exp (-G/2) := paired_cheaper large
  linarith only [hz,better]

theorem eventually_large {q : ℕ} {P : ScaleParams} :
    ∀ᶠ s in Scale.large q P, 12 * log 2 < (radius P).inner * s.H.card := by
  have lim : Tendsto (fun s : Scale q P => log s.m) (Scale.large q P) atTop :=
    tendsto_log_atTop.comp Scale.tendsto_m_real
  have t := (lim.const_mul_atTop P.c_pos).const_mul_atTop (radius P).inner_pos
  filter_upwards [t.eventually_gt_atTop (12 * log 2)] with s hs
  exact hs.trans_le (mul_le_mul_of_nonneg_left s.regH.le_card (radius P).inner_pos.le)

#print axioms payback
#print axioms eventually_large
end Orbit23
