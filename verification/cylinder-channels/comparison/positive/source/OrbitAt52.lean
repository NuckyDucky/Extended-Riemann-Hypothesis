import OrbitAllPowers
import OrbitCostExample

/-!
# A numerical crossing and an actual cylinder determinant

At physical base t² and J=1 take E=52 and regularity 1/8.
The cutoff on the gain is 26303. The proof uses the selected
price pair only at that number, then recovers a common regular
scale and an exact matrix inequality for every direction.
-/
namespace FieldTarget.OrbitAt52
open NumberField Filter Real MinimalCompositum PrimePairs
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes CylinderDet DeterminantBudget

noncomputable def params : ScaleParams := ⟨52,by decide,1/8,by norm_num⟩

theorem price : 26302.77513 < OrbitPrices.ceiling Upper params ∧
    OrbitPrices.ceiling Upper params < 26302.77514 := by
  rw [OrbitCostExample.ceiling_eq,upper_finrank]
  exact OrbitCostExample.decimal

attribute [local instance] readKnowledge

theorem fixed :
    ∃ q : ℕ, q.Prime ∧ 1000000 ≤ q ∧ OrbitCap.Raw Upper q params := by
  obtain ⟨Q,hq⟩ := hasDigitPrimes Upper 1000000
  obtain ⟨H,J,h⟩ := OrbitGuard.sufficient Q
  obtain ⟨C,hb⟩ := OrbitContext.from_circuits
    (OrbitJob.digit Fan.splitting Resonance.pulse Q hq.le params H J)
  refine ⟨Q.q,Q.prime_q,hq.le,h params ⟨C,?_⟩⟩
  filter_upwards [hb 26303] with s hs
  obtain ⟨f,E,hE,hE',ι,hι,n,hn,V,a,y,w,b⟩ := hs
  exact ⟨f,E,hE,hE',ι,hι,n,hn,V,a,y,w,26303,lt_trans price.2 (by norm_num),b⟩

theorem matrices :
    ∃ q : ℕ, q.Prime ∧ 1000000 ≤ q ∧ ∀ᶠ n : ℕ in atTop,
      ∃ s : Scale q params, s.b = q^n ∧ s.m = s.b^52 ∧
        s.X = Xval (s.b^2) ((s.b^2)^1) ∧ s.H.carrier.Nonempty ∧
        ∀ g : Gal(Upper/ℚ), ∃ t ∈ s.H.carrier,
          height (copies (s.core.primes (t / s.X)) (count (scaleModulus s) g)) <
          precision Upper (scaleModulus s) * (log q / 24 + (s.b:ℝ) / s.m) := by
  obtain ⟨q,hq,hbig,h⟩ := fixed
  have hp := tendsto_pow_atTop_atTop_of_one_lt hq.one_lt
  obtain ⟨_,_,hL⟩ := OrbitRegular.regular hq.two_le (by decide : 1 ≤ 52)
  obtain ⟨_,hx,hH⟩ := OrbitCostExample.auxiliary
  refine ⟨q,hq,hbig,?_⟩
  filter_upwards [hp.eventually hH,hp.eventually hL,hp.eventually h,
    hp.eventually (eventually_ge_atTop 2)] with n hr hl hb ht
  obtain ⟨H,hreg⟩ := hr
  obtain ⟨L,C,_,reg,_⟩ := hl
  have he := (pow_mul q n 52).symm
  let s : Scale q params := ⟨q^n,(q^n)^52,n*52,ht,rfl,he,L,C,H,reg,hreg⟩
  refine ⟨s,rfl,rfl,hx _,OrbitRegular.carrier ht (by decide : 1 ≤ 52)
    (by norm_num : (0:ℝ)<1/8) hreg,?_⟩
  intro g
  have hneg : ¬ BandExcess s.b s.m q s.H s.core (Module.finrank ℚ Upper) (primeWeight g) :=
    hb _ he L C H reg hreg g
  rw [BandExcess,upper_finrank,Nat.cast_ofNat] at hneg
  push Not at hneg
  obtain ⟨t,ht,hw⟩ := hneg
  exact ⟨t,ht,(exact_scale_pass s g ht).mpr hw⟩

end FieldTarget.OrbitAt52

#print axioms FieldTarget.OrbitAt52.price
#print axioms FieldTarget.OrbitAt52.fixed
#print axioms FieldTarget.OrbitAt52.matrices
