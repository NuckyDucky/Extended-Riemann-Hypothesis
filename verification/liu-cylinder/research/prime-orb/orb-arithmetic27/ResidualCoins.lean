import ResidualDecoder

/-! ## Uniform success and a common law against randomized decoders

Uses the OpenAI math plane and price API, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
noncomputable section
namespace OrbArithmetic.Residual
open Filter Real NumberField FieldTarget MeasureTheory
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.Extraction
open OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror (reflY reflY_zero reflY_one reflY_symm reflY_reflY reflY_eq)
open scoped Classical RealInnerProductSpace Topology
set_option linter.concreteInstances false
set_option maxRecDepth 5000
set_option maxHeartbeats 950000

variable {K : Type} [Field K] [NumberField K] {Q : DigitPrime K} {sa : ScaleParams}
  {s : Scale Q.q sa} {E ι X : Type} {n C : ℕ} {V : View Plane E}
  {a : ι → Low Q E} {y : Fin n → E → 𝓞 K}

variable {F κ : Type} {W : View Plane F} {b : κ → Low Q F} {z : Fin n → F → 𝓞 K}

open OrbArithmetic.Channel
variable {T Y : Type} {G : ColdPrice K} {J : ColdPrice (ZMod Q.q)}

variable {S : Type} [Fintype E] [Fintype S] {D M : ℝ} {g : E → Y} {z : E → S}
  {q : Lift g z D} {A : Set S}

variable {R : Type} [Fintype R] {p : R → ℝ} {a₀ : ℝ}

def average (p : R → ℝ) (w : R → E → ℝ) (u : E) := ∑ r, p r * w r u

theorem total_average (q : Lift g z D) (A : Set S) (p : R → ℝ) (w : R → E → ℝ) :
    total q A (average p w) = ∑ r, p r * total q A (w r) := by
  unfold total average
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ.filter (· ∈ A))]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun e _ => mul_left_comm .. 

theorem mean_le (q : Lift g z D) (A : Set S) (hp : p ∈ laws R) (w : R → E → ℝ)
    (h : ∀ r, total q A (w r) ≤ M) :
    total q A (average p w) ≤ M := by
  rw [total_average]
  calc
    _ ≤ ∑ r, p r * M := Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (h r) (hp.1 r)
    _ = _ := by rw [← Finset.sum_mul,hp.2,one_mul]

theorem worst (q : Lift g z D) (A : Set S) (w : E → ℝ)
    (hw : ∀ u, z u ∈ A → a₀ ≤ w u) :
    a₀ * Nat.card A ≤ total q A w := by
  have h := total_lower q A w (fun _ => a₀) hw
  simpa only [Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.sum_const,nsmul_eq_mul,
    mul_comm a₀] using h

/-- All first answers, supplements and finite random seeds can be chosen
after q. The seed law is independent of the unknown state. -/
theorem coins (q : Lift g z D) (hd : 0 ≤ D) (hp : p ∈ laws R)
    (c : R → E → X) (ok : R → Set E) (h : ∀ r, Reads g z A (c r) (ok r))
    (bound : ∀ r, (Nat.card (Set.range (c r)) : ℝ) ≤ M) :
    total q A (average p (win ∘ ok)) ≤ D * M :=
  mean_le q A hp _ (fun r =>
    (success q hd (h r)).trans (mul_le_mul_of_nonneg_left (bound r) hd))

theorem randomized (q : Lift g z D) (hd : 0 ≤ D) (hp : p ∈ laws R)
    (c : R → E → X) (ok : R → Set E) (h : ∀ r, Reads g z A (c r) (ok r))
    (bound : ∀ r, (Nat.card (Set.range (c r)) : ℝ) ≤ M)
    (hw : ∀ u, z u ∈ A → a₀ ≤ average p (win ∘ ok) u) :
    a₀ * Nat.card A ≤ D * M :=
  (worst q A _ hw).trans (coins q hd hp c ok h bound)

#print axioms total_average
#print axioms mean_le
#print axioms worst
#print axioms coins
#print axioms randomized
end OrbArithmetic.Residual
