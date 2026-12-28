import StripInstall
import HorizonChosen

/-! ## Exact finite bound from the total measured spike set

The physical endpoint of each strip and the terminal parameter
are internal choices. Taking these allowances to their infimum
only bounds a real number. No limiting sensor family is assumed.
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


lemma can_shrink {a b : ℝ}
    (h : ∀ t : ℝ, 1 ≤ t → a ≤ b + 7*exp (-t)) : a ≤ b := by
  by_contra! no
  let t := max 1 (1 - log ((a-b)/7))
  have pos : 0 < (a-b)/7 := by have := sub_pos.mpr no; positivity
  have small : exp (-t) < (a-b)/7 := by
    rw [← lt_log_iff_exp_lt pos]
    unfold t
    linarith only [le_max_right (1:ℝ) (1-log ((a-b)/7))]
  linarith only [small,h t (le_max_left _ _)]

theorem cap {s : Scale Q.q sa} {C j : ℕ} {E T R W p σ F : ℝ}
    (ok : Ready Q (C+j) s) (he : 0 ≤ E)
    (hw : 0 < W) (mode : Plan (Module.finrank ℚ K) R p) (hr : 1 ≤ R) (hs : 0 ≤ σ)
    (space : s.m*Q.c + E + R <
      s.m*(s.core.logLength/(Module.finrank ℚ K)) + W/(Module.finrank ℚ K))
    (fit : E + reserve (W/((fineRadius (C+j) s.m ok.tall).inner/2)) σ ≤ F)
    (test : Horizon.PriceTest Q s C E T) (g : Gal(K/ℚ))
    (high : ENNReal.ofReal W ≤ volume (spike s (Module.finrank ℚ K) (primeWeight g) F)) :
    T ≤ 1/(s.m:ℝ)^j + 1/(s.b:ℝ)^39 + exp (-σ) + p := by
  obtain ⟨A,_,_,H,i,J,pf,red,L,_,_,ι,_,n,_,V,a,y,adm,narrow,β,f,det,cost⟩ := test
  apply can_shrink
  intro t ht
  have extra := lt_add_of_pos_right (p) (exp_pos (-t))
  obtain ⟨w⟩ := assemble Q C j ok hw mode hr extra g⁻¹ E σ he hs space
    (by rw [inv_inv]; exact high.trans (measure_mono (raise_area fit)))
    H i pf adm narrow t ht
  have h := cost.trans (w.joint red f det)
  unfold billAt at h
  linarith only [h,exp_pos (-t)]

#print axioms can_shrink
#print axioms cap
end OrbArithmetic.Rungs
