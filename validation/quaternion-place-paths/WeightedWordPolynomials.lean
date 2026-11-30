import ScaledDottieTurns

/-! A signed coefficient is a displacement scale together with an order
choice. Both words execute one turn at every coefficient position. -/

namespace SuperZeta.Reciprocal

private def coefficientTurn (left : Bool) (a : ℤ) : Bool × ℕ :=
  (if a = 0 then true else if 0 < a then left else !left, a.natAbs)

/-- Coefficients are in increasing order of degree. -/
def coefficientWord (left : Bool) (coefficients : List ℤ) : List (Bool × ℕ) :=
  coefficients.map (coefficientTurn left)

/-- Evaluate the coefficient list by Horner's rule. -/
def coefficientValue {R : Type*} [Ring R] (d : R) (coefficients : List ℤ) : R :=
  coefficients.foldr (fun (a : ℤ) v ↦ (a : R) + d * v) 0

theorem coefficientWord_length (left : Bool) (coefficients : List ℤ) :
    (coefficientWord left coefficients).length = coefficients.length := by
  simp [coefficientWord]

private theorem coefficientTurn_gap {R : Type*} [CommRing R] (c : Bool → R) (a : ℤ) :
    weightedTurnCurvature c (coefficientTurn true a) -
      weightedTurnCurvature c (coefficientTurn false a) = (a : R) * (c true - c false) := by
  rcases lt_trichotomy a 0 with h | rfl | h
  · have hw : max 1 a.natAbs = a.natAbs := max_eq_right
      (Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr h.ne))
    have hcast : (a.natAbs : ℤ) = -a := by rw [Int.natCast_natAbs, abs_of_neg h]
    have hc : (a.natAbs : R) = -(a : R) := by
      simpa only [Int.cast_natCast, Int.cast_neg] using congrArg (fun z : ℤ ↦ (z : R)) hcast
    simp only [coefficientTurn, h.ne, h.not_gt, ite_false, Bool.not_true, Bool.not_false,
      weightedTurnCurvature, turnWeight, hw, hc]
    ring
  · simp [coefficientTurn]
  · have hw : max 1 a.natAbs = a.natAbs := max_eq_right
      (Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr h.ne'))
    have hcast : (a.natAbs : ℤ) = a := Int.natAbs_of_nonneg h.le
    have hc : (a.natAbs : R) = (a : R) := by
      simpa only [Int.cast_natCast] using congrArg (fun z : ℤ ↦ (z : R)) hcast
    simp only [coefficientTurn, h.ne', h, ite_false, ite_true, weightedTurnCurvature,
      turnWeight, hw, hc, mul_sub]

theorem coefficientWord_curvature_gap {R : Type*} [CommRing R] (d : R) (c : Bool → R)
    (coefficients : List ℤ) :
    wordCurvature d (weightedTurnCurvature c) (coefficientWord true coefficients) -
      wordCurvature d (weightedTurnCurvature c) (coefficientWord false coefficients) =
      (c true - c false) * coefficientValue d coefficients := by
  induction coefficients with
  | nil => simp [coefficientWord, coefficientValue, wordCurvature]
  | cons a tail ih =>
    change (weightedTurnCurvature c (coefficientTurn true a) +
        d * wordCurvature d (weightedTurnCurvature c) (coefficientWord true tail)) -
      (weightedTurnCurvature c (coefficientTurn false a) +
        d * wordCurvature d (weightedTurnCurvature c) (coefficientWord false tail)) =
      (c true - c false) * ((a : R) + d * coefficientValue d tail)
    linear_combination coefficientTurn_gap c a + d * ih

/-- Ordered centered Dottie turns realize any integer polynomial as a
multiplier of the normalized second-derivative gap. -/
theorem coefficientDottieTurnWord_gap {L P M : ℂ} (h : step L (P, M) = (P, M))
    (hd : -L ^ 2 * P * M ≠ 0) (coefficients : List ℤ) :
    let d := -L ^ 2 * P * M
    let A := evalTurnWord (weightedCenteredTurn L P M) (coefficientWord true coefficients)
    let B := evalTurnWord (weightedCenteredTurn L P M) (coefficientWord false coefficients)
    deriv (deriv A) 0 / deriv A 0 - deriv (deriv B) 0 / deriv B 0 =
      (-2 * L + L ^ 2 * (P - M)) * coefficientValue d coefficients := by
  dsimp only
  rw [weightedCenteredTurnWord_second_ratio h hd, weightedCenteredTurnWord_second_ratio h hd,
    coefficientWord_curvature_gap]
  congr 1
  simp only [centeredTurnCurvature]
  ring

#print axioms coefficientWord_length
#print axioms coefficientWord_curvature_gap
#print axioms coefficientDottieTurnWord_gap

end SuperZeta.Reciprocal
