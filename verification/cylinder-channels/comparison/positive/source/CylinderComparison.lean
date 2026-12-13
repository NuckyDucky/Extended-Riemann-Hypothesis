import CylinderFloor
import OrbitCeiling
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Exists
import OrbitFrobChebotarev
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
  obtain ⟨H,J,exc⟩ := OrbitCeiling.exclusion K cheb Q
  obtain ⟨C,hw⟩ := floor_rate Q hq P H J
  have h := rate_pos Q
  filter_upwards [exc P C (rate Q/4) (by positivity), hw _ (half_lt_self h),
    Scale.tendsto_m.eventually OrbitSurplus.one_digit] with s cap good he
  obtain ⟨n,hn⟩ := good.exists
  obtain ⟨_,E,_,_,ι,_,V,lows,y,had,hg⟩ := hn
  change (1:ℝ) ≤ (DigitSum.extra s.m:ℝ) at he
  have hb : rate Q/4 < rate Q/2 * (DigitSum.extra s.m:ℝ) :=
    lt_of_lt_of_le (by linarith only [h]) (le_mul_of_one_le_right (half_pos h).le he)
  exact cap had (hb.trans_le hg)

theorem all_late (K : IntermediateField ℚ ℂ) [NumberField K] [IsGalois ℚ K] :
    ∃ q : ℕ, q.Prime ∧ ∀ P : ScaleParams,
      ∀ᶠ s in Scale.large q P, ∀ g : Gal(K/ℚ), ¬ s.Excess g := by
  obtain ⟨Q,hq⟩ := hasDigitPrimes K 1000000
  exact ⟨Q.q,Q.prime_q,no_excess K (FieldTarget.OrbitFrob.chebotarev K (frobAnalytic K)) Q hq.le⟩

end FieldTarget.CylinderComparison

#print axioms FieldTarget.CylinderComparison.no_excess
#print axioms FieldTarget.CylinderComparison.all_late
