import RelativeTurnMass
import RelativeGrid
import PaintedMatrixTurn

/-!
# A complete comparison band on the painted cylinder

No removal of small primes or asymptotic equality is needed. The scale
geometry itself places every prime in the band beyond the discriminants.
-/

namespace FieldTarget.PrimePairs.TurnReading
open NumberField MinimalCompositum PrimeHorn CylinderBand CylinderBand.Twelve
open RelativeSelector Filter
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open scoped Classical

noncomputable section
variable {q : ℕ} {A : ScaleParams}

/-- The dilation bounds and the buffer exponent imply p ≥ m² b⁹⁸. -/
theorem core_lower (s : Scale q A) {t : ℝ} (ht : t ∈ s.H.carrier)
    {p : Nat.Primes} (hp : p ∈ s.core.primes (t / s.X)) :
    s.m ^ 2 * s.b ^ 98 ≤ p.val := by
  have h₁ := (s.regH.subset ht).2
  have h₂ := (s.regL.subset (s.regL.core_subset (s.core.mem_primes.mp hp))).1
  have hb : 0 < (s.b : ℝ) := by exact_mod_cast s.b_pos
  rw [div_mul_eq_mul_div, div_le_div_iff₀ hb s.X_pos, one_mul] at h₂
  have h₃ : (s.m:ℝ)^2 * (s.b:ℝ)^98 * (s.b:ℝ)^2 ≤ p.val * (s.b:ℝ)^2 := by
    calc
      _ = s.X := by rw [s.X_eq, mul_assoc, ← pow_add]
      _ ≤ t * p.val * s.b := h₂
      _ ≤ (s.b : ℝ) * p.val * s.b := by gcongr
      _ = _ := by ring
  exact_mod_cast le_of_mul_le_mul_right h₃ (sq_pos_of_pos hb)

theorem core_good (s : Scale q A) {t : ℝ} (ht : t ∈ s.H.carrier)
    {p : Nat.Primes} (hp : p ∈ s.core.primes (t / s.X)) : 23 < p.val := by
  have h : 2 ^ 2 * 2 ^ 98 ≤ s.m ^ 2 * s.b ^ 98 :=
    Nat.mul_le_mul (Nat.pow_le_pow_left s.m_ge _) (Nat.pow_le_pow_left s.b_ge _)
  exact lt_of_lt_of_le (by decide +kernel) (h.trans (core_lower s ht hp))

def readWeight (P : PlaceChoices) (p : Nat.Primes) : ℝ :=
  matrixTurn P p.val * dLog p / 2

theorem matrix_prime (P : PlaceChoices) (g : Turn) (p : Nat.Primes)
    (h23 : 23 < p.val) : readWeight P p = primeWeight g.val p := by
  rw [readWeight, matrixTurn_eq P p.property h23, prime_eq P g p h23, bit]

theorem band_eq (P : PlaceChoices) (g : Turn) (s : Scale q A)
    {t : ℝ} (ht : t ∈ s.H.carrier) :
    s.core.weight (t / s.X) (readWeight P) =
      s.core.weight (t / s.X) (primeWeight g.val) :=
  Finset.sum_congr rfl fun p hp => matrix_prime P g p (core_good s ht hp)

def threshold (s : Scale q A) : ℝ := Real.log q / 24 + (s.b:ℝ) / s.m

def PaintedCap (P : PlaceChoices) (q : ℕ) : Prop :=
  ∀ A : ScaleParams, ∀ᶠ s in Scale.large q A,
    ∃ t ∈ s.H.carrier, s.core.weight (t / s.X) (readWeight P) < threshold s

theorem failure_iff (P : PlaceChoices) (s : Scale q A) (g : Turn) :
    (∀ t ∈ s.H.carrier, threshold s ≤ s.core.weight (t / s.X) (readWeight P)) ↔
      s.Excess g.val⁻¹ := by
  rw [Scale.Excess, BandExcess, inv_inv, upper_finrank]
  refine forall_congr' fun t => forall_congr' fun ht => ?_
  rw [band_eq P g s ht, threshold, Nat.cast_ofNat]
  rfl

theorem cap_iff (P : PlaceChoices) (q : ℕ) :
    PaintedCap P q ↔ RelativeGrid.Cap lowerInclusion q := by
  rw [RelativeGrid.cap_iff, PaintedCap]
  refine forall_congr' fun A => eventually_congr ?_
  filter_upwards with s
  simp only [← failure_iff P s, not_forall, not_le, exists_prop]
  exact ⟨fun h _ => h,fun h => h turn_nonempty.some⟩

end
end FieldTarget.PrimePairs.TurnReading

#print axioms FieldTarget.PrimePairs.TurnReading.core_lower
#print axioms FieldTarget.PrimePairs.TurnReading.core_good
#print axioms FieldTarget.PrimePairs.TurnReading.matrix_prime
#print axioms FieldTarget.PrimePairs.TurnReading.band_eq
#print axioms FieldTarget.PrimePairs.TurnReading.failure_iff
#print axioms FieldTarget.PrimePairs.TurnReading.cap_iff
