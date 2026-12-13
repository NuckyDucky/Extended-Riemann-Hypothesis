import PacketBridge

/-!
# Reading the residue-one turn from the painted matrix row

The turn row has squared norm 12. Doubling the project's normalization by
24 gives its indicator. The same indicator can be read by the quaternion
axis operation on the total, parity and signed-trace marks.
-/

namespace CylinderBand.Twelve

open PrimeHorn FieldTarget.PrimePairs FieldTarget.PrimePairs.ClassReadout
open FieldTarget.PrimePairs.TwistPaint Finset
open scoped Classical Quaternion

noncomputable section

def matrixRowTurn (i : Idx) : ℝ :=
  2 * ((∑ k, M (ix (1, .turn)) k * M i k) / 24)

def matrixTurn (P : PlaceChoices) (p : ℕ) : ℝ := matrixRowTurn (ix (paintAt P p))

theorem matrixRowTurn_eq (i : Idx) :
    matrixRowTurn i = if i = ix (1, .turn) then 1 else 0 := by
  rw [matrixRowTurn, row_dot]
  by_cases h : i = ix (1, .turn)
  · subst i
    norm_num [multiplicity, ix, col]
  · simp [h, Ne.symm h]

theorem matrixTurn_eq_unit (P : PlaceChoices) {p : ℕ} (hp : unit12 p) :
    matrixTurn P p = if p % 12 = 1 ∧ kindAt P p = .turn then 1 else 0 := by
  have ht : (1, Kind.turn) ∈ labels := by simp [labels]
  have he : ix (paintAt P p) = ix (1, .turn) ↔ paintAt P p = (1, .turn) :=
    ⟨ix_inj (paint_mem P hp) ht, congrArg ix⟩
  simp only [matrixTurn, matrixRowTurn_eq, he]
  simp [paintAt]

theorem prime_unit12 {p : ℕ} (hp : Nat.Prime p) (h23 : 23 < p) : unit12 p := by
  have h2 : ¬ 2 ∣ p := fun hd => by
    have := (Nat.prime_dvd_prime_iff_eq (by decide +kernel : Nat.Prime 2) hp).mp hd
    omega
  have h3 : ¬ 3 ∣ p := fun hd => by
    have := (Nat.prime_dvd_prime_iff_eq (by decide +kernel : Nat.Prime 3) hp).mp hd
    omega
  unfold unit12
  omega

theorem matrixTurn_eq (P : PlaceChoices) {p : ℕ} (hp : Nat.Prime p) (h23 : 23 < p) :
    matrixTurn P p = if p % 12 = 1 ∧ kindAt P p = .turn then 1 else 0 :=
  matrixTurn_eq_unit P (prime_unit12 hp h23)

theorem matrixTurn_independent (P P' : PlaceChoices) (p : ℕ) :
    matrixTurn P p = matrixTurn P' p := by
  simp only [matrixTurn, paintAt, kindAt, independent P P' p]

/-- The same scalar from the quaternion operations in TwistPaint, with the
third imaginary coordinate carrying its original negative sign. -/
theorem matrixTurn_quaternion (P : PlaceChoices) {p : ℕ} (hp : unit12 p) :
    matrixTurn P p =
      (upperRead (twist p 1) + upperRead (twist p (parity (signedPrimeCoefficient P p))) +
        upperRead (twist p (signedPrimeCoefficient P p))) / 12 := by
  rw [matrixTurn_eq_unit P hp, twist_filter, twist_filter, twist_filter]
  by_cases h : p % 12 = 1 <;> rcases possible P p with hc | hc | hc <;>
    norm_num [h, hc, kindAt, parity]

/-- Aggregate the matrix indicators with arbitrary real weights. Three
quaternion packets suffice without keeping the individual rows. -/
theorem matrixTurn_packet (P : PlaceChoices) (S : Finset ℕ) (hs : ∀ p ∈ S, unit12 p)
    (b : ℕ → ℝ) :
    (∑ p ∈ S, b p * matrixTurn P p) =
      (project 1 (packet S b) +
        project 1 (packet S (fun p => b p * parity (signedPrimeCoefficient P p))) +
        project 1 (packet S (fun p => b p * signedPrimeCoefficient P p))) / 3 := by
  have he : (∑ p ∈ S, b p * matrixTurn P p) =
      ClassReadout.mass 1 1 S b (signedPrimeCoefficient P) := by
    refine sum_congr rfl fun p hp => ?_
    rw [matrixTurn_eq_unit P (hs p hp)]
    by_cases h : p % 12 = 1 <;> rcases possible P p with hc | hc | hc <;>
      norm_num [h, hc, kindAt]
  rw [he]
  have hr := (recover (r := 1) (by left; rfl) S hs b P).2.2
  linarith only [hr]

end
end CylinderBand.Twelve

#print axioms CylinderBand.Twelve.matrixRowTurn_eq
#print axioms CylinderBand.Twelve.matrixTurn_eq_unit
#print axioms CylinderBand.Twelve.prime_unit12
#print axioms CylinderBand.Twelve.matrixTurn_eq
#print axioms CylinderBand.Twelve.matrixTurn_independent
#print axioms CylinderBand.Twelve.matrixTurn_quaternion
#print axioms CylinderBand.Twelve.matrixTurn_packet
