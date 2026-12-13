import RelativePaintedBand
import CylinderDetError

/-!
# Turning the painted contradiction around

At a prescribed scale and dilation, strict success is a single finite
determinant check. Persistent excess has a converse with all precisions.
-/
namespace FieldTarget.PrimePairs.TurnReading
open NumberField MinimalCompositum PrimeHorn CylinderBand CylinderBand.Twelve
open RelativeSelector Filter CylinderDet
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open scoped Classical
noncomputable section

def density (P : PlaceChoices) (p : Nat.Primes) : ℝ :=
  matrixTurn P p.val * (((p.val:ℝ)-1) / p.val^2) / 2

theorem density_nonneg (P : PlaceChoices) (p : Nat.Primes) : 0 ≤ density P p := by
  have h : 0 ≤ (p.val:ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast p.property.one_lt.le)
  rw [density, matrixTurn, matrixRowTurn_eq]
  split <;> positivity

variable {q : ℕ} {A : ScaleParams}

def sample (s : Scale q A) (t : ℝ) : Finset Nat.Primes := s.core.primes (t / s.X)

theorem total_eq (P : PlaceChoices) (s : Scale q A) (t : ℝ) :
    total (sample s t) (density P) = s.core.weight (t / s.X) (readWeight P) := by
  apply Finset.sum_congr rfl
  intro p _
  rw [density, readWeight, dLog]
  ring

def Witness (x : Nat.Primes → ℝ) (s : Scale q A) (t : ℝ) (n : ℕ) : Prop :=
  0 < n ∧ bill (sample s t) (high x n) < n * threshold s

theorem finite_iff (P : PlaceChoices) (s : Scale q A) (t : ℝ) :
    (∃ n, Witness (density P) s t n) ↔ s.core.weight (t / s.X) (readWeight P) < threshold s := by
  rw [← total_eq, pass_iff _ _ (fun p _ => density_nonneg P p)]
  rfl

theorem residual {P : PlaceChoices} {s : Scale q A} {t : ℝ}
    {n : ℕ} (hn : 0 < n) (hf : ¬ Witness (density P) s t n) :
    threshold s - s.core.weight (t / s.X) (readWeight P) ≤ errorMass (sample s t) / n := by
  rw [← total_eq]
  exact margin_of_failed _ _ (fun p _ => density_nonneg P p) hn
    (le_of_not_gt fun h => hf ⟨hn,h⟩)

/-- This is an exact equivalence at a single scale, for either direction. -/
theorem obstruction (P : PlaceChoices) (s : Scale q A) (g : Turn) :
    s.Excess g.val⁻¹ ↔ ∀ t ∈ s.H.carrier, ∀ n, ¬ Witness (density P) s t n := by
  rw [← failure_iff P s]
  refine forall_congr' fun t => forall_congr' fun _ => ?_
  rw [← not_lt, ← finite_iff P s t, not_exists]

def DetCap (x : Nat.Primes → ℝ) (q : ℕ) : Prop :=
  ∀ A : ScaleParams, ∀ᶠ s in Scale.large q A,
    ∃ t ∈ s.H.carrier, ∃ n, Witness x s t n

theorem det_iff (P : PlaceChoices) (q : ℕ) :
    DetCap (density P) q ↔ RelativeGrid.Cap lowerInclusion q := by
  rw [← cap_iff P q, DetCap, PaintedCap]
  simp only [finite_iff]

/-- All sufficiently large precisions work once a dilation passes strictly. -/
theorem stable (P : PlaceChoices) (s : Scale q A) (t : ℝ)
    (h : ∃ n, Witness (density P) s t n) :
    ∀ᶠ n in atTop, Witness (density P) s t n := by
  have hs := (finite_iff P s t).mp h
  rw [← total_eq] at hs
  exact (eventually_gt_atTop 0).and (precise _ _ (fun p _ => density_nonneg P p) hs)

end
end FieldTarget.PrimePairs.TurnReading

#print axioms FieldTarget.PrimePairs.TurnReading.density_nonneg
#print axioms FieldTarget.PrimePairs.TurnReading.total_eq
#print axioms FieldTarget.PrimePairs.TurnReading.finite_iff
#print axioms FieldTarget.PrimePairs.TurnReading.residual
#print axioms FieldTarget.PrimePairs.TurnReading.obstruction
#print axioms FieldTarget.PrimePairs.TurnReading.det_iff
#print axioms FieldTarget.PrimePairs.TurnReading.stable
