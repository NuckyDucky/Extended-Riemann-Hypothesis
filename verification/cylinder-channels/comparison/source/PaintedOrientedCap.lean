import PaintedDetCap
import PaintedTurnOrder
import OrientedLift

/-!
# A two-coordinate witness for the painted band

At fixed scale, dilation and positive precision every retained prime can
be read from the axis killed modulo p. The two directions come from the
adjacent path marks. A pair satisfying all signed congruences passes exactly
when its nonzero determinant is small enough. Existence of such a pair is
equivalent to the diagonal witness, including at the same precision.
-/

namespace FieldTarget.PrimePairs.TurnReading

open PrimeHorn CylinderBand CylinderBand.Twelve CylinderBand.Order CylinderDet
open RelativeSelector Filter Matrix
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open scoped Classical

noncomputable section

local instance (priority := 5000) : DecidableEq (Fin 2) := instDecidableEqFin 2

variable {q : ℕ} {A : ScaleParams} (P : PlaceChoices) (s : Scale q A) {t : ℝ}

def direction (p : Nat.Primes) : Bool := rightTag P p.val

def twoTable (t : ℝ) (n : ℕ) :=
  oriented (sample s t) (direction P) (high (density P) n)

theorem high_pos_iff {n : ℕ} (hn : 0 < n) (p : Nat.Primes) :
    0 < high (density P) n p ↔ matrixTurn P p.val = 1 := by
  have hp : 1 < (p.val : ℝ) := by exact_mod_cast p.property.one_lt
  have hd : 0 < (p.val : ℝ) - 1 := sub_pos.mpr hp
  rw [high, Nat.ceil_pos, density, matrixTurn, matrixRowTurn_eq]
  split
  · exact iff_of_true (by positivity) rfl
  · norm_num

private theorem good_two (ht : t ∈ s.H.carrier) : ∀ p ∈ sample s t, 2 < p.val :=
  fun _ hp => lt_trans (by norm_num) (core_good s ht hp)

theorem read_axis (ht : t ∈ s.H.carrier) {n : ℕ} (hn : 0 < n) (p : Nat.Primes) (b : Bool) :
    (∀ i, (p.val : ℤ) ∣ (twoTable P s t n *ᵥ axis b) i) ↔
      p ∈ sample s t ∧ rightTag P p.val = b ∧ matrixTurn P p.val = 1 := by
  rw [twoTable, axis_mod_iff _ _ _ (good_two s ht), high_pos_iff P hn]
  rfl

theorem read_axis_step (ht : t ∈ s.H.carrier) {n : ℕ} (hn : 0 < n)
    (p : Nat.Primes) (b : Bool) (h : ∀ i, (p.val : ℤ) ∣ (twoTable P s t n *ᵥ axis b) i)
    (j : Fin 3) :
    readStep (paintedPath (sexticStep P) p.val) (paintedPath (sexticStep P) (p.val+1)) j =
      if b then j + 1 else j + 2 := by
  obtain ⟨hp, hb, hm⟩ := (read_axis P s ht hn p b).mp h
  rw [painted_turn P p.property (core_good s ht hp) hm, hb]

theorem twoTable_iff (ht : t ∈ s.H.carrier) (n : ℕ) :
    Witness (density P) s t n ↔
      0 < n ∧ Real.log ((twoTable P s t n).det : ℝ) < n * threshold s := by
  rw [twoTable, det_oriented _ _ _ (good_two s ht)]
  rfl

def LiftWitness (t : ℝ) (n : ℕ) : Prop :=
  0 < n ∧ ∃ x y : ℤ,
    Lift (sample s t) (direction P) (high (density P) n) x y ∧
    x ^ 2 - y ^ 2 ≠ 0 ∧ Real.log |((x ^ 2 - y ^ 2 : ℤ) : ℝ)| < n * threshold s

theorem liftWitness_iff (ht : t ∈ s.H.carrier) (n : ℕ) :
    LiftWitness P s t n ↔ Witness (density P) s t n := by
  rw [Witness, bill_lt_iff_lift _ (direction P) _ (good_two s ht)]
  rfl

theorem crt_sufficient (ht : t ∈ s.H.carrier) {n : ℕ} (hn : 0 < n) {x : ℤ}
    (hx : Lift (sample s t) (direction P) (high (density P) n) x 1)
    (hne : x ^ 2 - 1 ≠ 0)
    (hlog : Real.log |((x ^ 2 - 1 : ℤ) : ℝ)| < n * threshold s) :
    Witness (density P) s t n := by
  apply (liftWitness_iff P s ht n).mp
  exact ⟨hn, x, 1, hx, by simpa using hne, by simpa using hlog⟩

theorem lift_finite_iff (ht : t ∈ s.H.carrier) :
    (∃ n, LiftWitness P s t n) ↔ s.core.weight (t / s.X) (readWeight P) < threshold s := by
  simp only [liftWitness_iff P s ht, finite_iff P s t]

theorem lift_obstruction (g : Turn) :
    s.Excess g.val⁻¹ ↔ ∀ t ∈ s.H.carrier, ∀ n, ¬ LiftWitness P s t n := by
  rw [obstruction P s g]
  exact forall_congr' fun t => forall_congr' fun ht => forall_congr' fun n =>
    not_congr (liftWitness_iff P s ht n).symm

theorem lift_criterion (q : ℕ) :
    (∀ A : ScaleParams, ∀ᶠ s in Scale.large q A,
      ∃ t ∈ s.H.carrier, ∃ n, LiftWitness P s t n) ↔ RelativeGrid.Cap lowerInclusion q := by
  rw [← det_iff P q, DetCap]
  refine forall_congr' fun A => Filter.eventually_congr (Filter.Eventually.of_forall fun s => ?_)
  exact exists_congr fun t => and_congr_right fun ht => exists_congr (liftWitness_iff P s ht)

end
end FieldTarget.PrimePairs.TurnReading

#print axioms FieldTarget.PrimePairs.TurnReading.high_pos_iff
#print axioms FieldTarget.PrimePairs.TurnReading.read_axis
#print axioms FieldTarget.PrimePairs.TurnReading.read_axis_step
#print axioms FieldTarget.PrimePairs.TurnReading.twoTable_iff
#print axioms FieldTarget.PrimePairs.TurnReading.liftWitness_iff
#print axioms FieldTarget.PrimePairs.TurnReading.crt_sufficient
#print axioms FieldTarget.PrimePairs.TurnReading.lift_finite_iff
#print axioms FieldTarget.PrimePairs.TurnReading.lift_obstruction
#print axioms FieldTarget.PrimePairs.TurnReading.lift_criterion
