import CylinderFloor
import CylinderCeiling
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Exists
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ChebotarevProof
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.FrobHecke

/-!
A *single* choice of prices and a single witness at each late scale
exclude all the Frobenius excesses at that scale simultaneously.
The digit, price, and analytic primitives come from OpenAI math.
-/

namespace FieldTarget.CylinderComparison

open Filter NumberField CylinderFloor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

theorem no_excess (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (cheb : Chebotarev K) (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (P : ScaleParams) :
    ∀ᶠ s in Scale.large Q.q P, ∀ g : Gal(K/ℚ), ¬ s.Excess g := by
  obtain ⟨H,J,exc⟩ := CylinderCeiling.exclusion K cheb Q
  obtain ⟨C,hw⟩ := floor_rate Q hq P H J
  have h := rate_pos Q
  filter_upwards [exc P C (1/8) (by norm_num), hw _ (half_lt_self h),
    exceeds P (half_pos h) (4+1/8)] with s cap good hb
  obtain ⟨n,hn⟩ := good.exists
  obtain ⟨_,E,_,_,ι,_,V,lows,y,had,hg⟩ := hn
  exact cap had (hb.trans_le hg)

theorem all_late (K : IntermediateField ℚ ℂ) [NumberField K] [IsGalois ℚ K] :
    ∃ q : ℕ, q.Prime ∧ ∀ P : ScaleParams,
      ∀ᶠ s in Scale.large q P, ∀ g : Gal(K/ℚ), ¬ s.Excess g := by
  obtain ⟨Q,hq⟩ := hasDigitPrimes K 1000000
  exact ⟨Q.q,Q.prime_q,no_excess K (chebotarev K (frobAnalytic K)) Q hq.le⟩

end FieldTarget.CylinderComparison

#print axioms FieldTarget.CylinderComparison.no_excess
#print axioms FieldTarget.CylinderComparison.all_late
