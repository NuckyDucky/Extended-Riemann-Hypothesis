import RayClosed
import RayEvent

/-! ## Chebotarev estimates for actual rational primes -/
noncomputable section
namespace OrbArithmetic.Sharp
open Filter Real Finset MeasureTheory
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open scoped Classical Topology
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
set_option linter.concreteInstances false

open NumberField

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {S : Finset Prime} {v L E F : ℝ} {M : ℕ} {A X Y : ℝ}

def ClassEstimate (K : Type) [Field K] [NumberField K] (S : Finset Prime) (v L E F : ℝ) :=
  ∀ C : Finset (Gal(K/ℚ)), Stable C →
    |(∑ p ∈ selected C S, log p.val) - C.card*(v / Module.finrank ℚ K)| ≤ C.card*E ∧
    |((selected C S).card:ℝ) - C.card*(L / Module.finrank ℚ K)| ≤ C.card*F ∧
    |(Module.finrank ℚ K:ℝ) * (selected C S).card -
      C.card * ((selected (univ : Finset (Gal(K/ℚ))) S).card:ℝ)| ≤
      2*C.card*(Cᶜ : Finset (Gal(K/ℚ))).card*F

lemma collect (t : ∀ g : Gal(K/ℚ),
    |(∑ p ∈ S, thetaWeight g p) - v / Module.finrank ℚ K| ≤ E ∧
    |(∑ p ∈ S, mass g p) - L / Module.finrank ℚ K| ≤ F) : ClassEstimate K S v L E F := by
  intro C hC
  have e : individual K S loc (v/Module.finrank ℚ K) E := fun g => (t g).1
  have f : individual K S (fun _ => 1) (L/Module.finrank ℚ K) F := by
    intro g
    simpa only [mul_one] using (t g).2
  refine ⟨total_bound hC e,?_,?_⟩
  · simpa only [total,sum_const,nsmul_eq_mul,mul_one] using total_bound hC f
  · simpa only [total,sum_const,nsmul_eq_mul,mul_one] using relative hC f

theorem chebotarev (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] :
    ∃ (M : ℕ) (A : ℝ), 100 ≤ M ∧ 1 ≤ A ∧
      (∀ X ≥ (2:ℝ), ∀ Y ≥ X, ClassEstimate K (betweenPrimes X Y) (Y-X)
         (∫ v in X..Y, 1/log v) (A*√Y*log Y^M) (A*√Y*log Y^(M-1))) ∧
      ∀ Y ≥ (3:ℝ), ClassEstimate K (through Y) Y (Li Y)
         ((A+3)*√Y*log Y^M) ((A+3)*√Y*log Y^(M-1)) := by
  obtain ⟨M,A,m,a,t⟩ := prime_intervals K
  exact ⟨M,A,m,a,fun X x Y y => collect (t X x Y y),fun Y y =>
    collect (at_edge m y (t 2 le_rfl Y (by linarith only [y])))⟩

theorem split_interval (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] :
    ∃ (M : ℕ) (A : ℝ), 100 ≤ M ∧ 1 ≤ A ∧
      ∀ X ≥ (2:ℝ), ∀ Y ≥ X,
        |(((betweenPrimes X Y).filter (Splits K)).card:ℝ) -
         (∫ v in X..Y, 1/log v)/Module.finrank ℚ K| ≤ A*√Y*log Y^(M-1) := by
  obtain ⟨M,A,m,a,h⟩ := prime_intervals K
  refine ⟨M,A,m,a,fun X x Y y => ?_⟩
  have e := (h X x Y y 1).2
  simpa only [mass_one,← sum_filter,sum_const,nsmul_eq_mul,mul_one] using e

#print axioms collect
#print axioms chebotarev
#print axioms split_interval
end OrbArithmetic.Sharp
