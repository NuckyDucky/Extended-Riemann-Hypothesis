import ReturnWordCancellation

/-! The two scalar returns of a Dottie fixed pair share a derivative when
each is centered at its own fixed point. Their second derivatives retain order. -/

noncomputable section

namespace SuperZeta.Reciprocal

open Complex Finset
open scoped BigOperators

def centeredReturn (L P z : ℂ) : ℂ := scalarReturn L (P + z) - P

/-- True marks the return from P. False marks the return from M. -/
def centeredTurns (L P M : ℂ) : Bool → ℂ → ℂ
  | true => centeredReturn L P
  | false => centeredReturn (-L) M

def centeredTurnCurvature (L P M : ℂ) : Bool → ℂ
  | true => -L - L ^ 2 * M
  | false => L - L ^ 2 * P

private theorem scalarReturn_deriv_hasDerivAt (L z : ℂ) :
    HasDerivAt (deriv (scalarReturn L))
      (deriv (scalarReturn L) z * (-L - L ^ 2 * exp (-L * z))) z := by
  have hE : HasDerivAt (fun u ↦ -L ^ 2 * exp (-L * u))
      (-L ^ 2 * (exp (-L * z) * (-L))) z := by
    simpa only [id_eq, mul_one] using
      ((((hasDerivAt_id z).const_mul (-L)).cexp).const_mul (-L ^ 2))
  have hder : deriv (scalarReturn L) =
      (fun w ↦ (-L ^ 2 * exp (-L * w)) * scalarReturn L w) :=
    funext fun w ↦ (scalar_hasDerivAt L w).deriv
  rw [hder]
  convert hE.fun_mul (scalar_hasDerivAt L z) using 1
  ring

private theorem centeredReturn_hasDerivAt (L P z : ℂ) :
    HasDerivAt (centeredReturn L P) (deriv (scalarReturn L) (P + z)) z := by
  change HasDerivAt (fun w : ℂ ↦ scalarReturn L (P + w) - P)
    (deriv (scalarReturn L) (P + z)) z
  simpa only [Function.comp_apply, id_eq, mul_one,
    (scalar_hasDerivAt L (P + z)).deriv] using
      (((scalar_hasDerivAt L (P + z)).comp z ((hasDerivAt_id z).const_add P)).sub_const P)

private theorem centeredReturn_deriv_hasDerivAt (L P z : ℂ) :
    HasDerivAt (deriv (centeredReturn L P))
      (deriv (scalarReturn L) (P + z) * (-L - L ^ 2 * exp (-L * (P + z)))) z := by
  have h : deriv (centeredReturn L P) = (fun w ↦ deriv (scalarReturn L) (P + w)) :=
    funext fun w ↦ (centeredReturn_hasDerivAt L P w).deriv
  rw [h]
  have hComp := (scalarReturn_deriv_hasDerivAt L (P + z)).comp z
    ((hasDerivAt_id z).const_add P)
  change HasDerivAt (fun w : ℂ ↦ deriv (scalarReturn L) (P + w))
    ((deriv (scalarReturn L) (P + z) * (-L - L ^ 2 * exp (-L * (P + z)))) * 1) z at hComp
  simpa only [mul_one] using hComp

theorem centeredTurn_derivative_data {L P M : ℂ} (h : step L (P, M) = (P, M))
    (t : Bool) :
    let d := -L ^ 2 * P * M
    let F := centeredTurns L P M t
    Differentiable ℂ F ∧ F 0 = 0 ∧ HasDerivAt F d 0 ∧
      HasDerivAt (deriv F) (d * centeredTurnCurvature L P M t) 0 := by
  dsimp only
  obtain ⟨hP, hM⟩ := (fixed_iff L P M).mp h
  have hSwap : step (-L) (M, P) = (M, P) :=
    (fixed_iff (-L) M P).mpr ⟨hM, by simpa only [neg_neg] using hP⟩
  obtain ⟨hPos, hPosD⟩ := fixed_return_multiplier h
  obtain ⟨hNeg, hNegD⟩ := fixed_return_multiplier hSwap
  have hdPos : deriv (scalarReturn L) P = -L ^ 2 * P * M := by
    rw [hPosD]
    simp only [lifts]
    ring
  have hdNeg : deriv (scalarReturn (-L)) M = -L ^ 2 * P * M := by
    rw [hNegD]
    simp only [lifts]
    ring
  have hDiff (t : Bool) : Differentiable ℂ (centeredTurns L P M t) := by
    intro z
    cases t
    · exact (centeredReturn_hasDerivAt (-L) M z).differentiableAt
    · exact (centeredReturn_hasDerivAt L P z).differentiableAt
  have hfix (t : Bool) : centeredTurns L P M t 0 = 0 := by
    cases t <;> simp [centeredTurns, centeredReturn, hPos, hNeg]
  have hFirst (t : Bool) : HasDerivAt (centeredTurns L P M t) (-L ^ 2 * P * M) 0 := by
    cases t
    · simpa only [centeredTurns, add_zero, hdNeg] using centeredReturn_hasDerivAt (-L) M 0
    · simpa only [centeredTurns, add_zero, hdPos] using centeredReturn_hasDerivAt L P 0
  have hSecond (t : Bool) : HasDerivAt (deriv (centeredTurns L P M t))
      ((-L ^ 2 * P * M) * centeredTurnCurvature L P M t) 0 := by
    cases t
    · simpa only [centeredTurns, centeredTurnCurvature, add_zero, hdNeg, neg_neg,
        neg_sq, ← hP] using centeredReturn_deriv_hasDerivAt (-L) M 0
    · simpa only [centeredTurns, centeredTurnCurvature, add_zero, hdPos, ← hM] using
        centeredReturn_deriv_hasDerivAt L P 0
  exact ⟨hDiff t, hfix t, hFirst t, hSecond t⟩

theorem centeredTurnWord_derivatives {L P M : ℂ} (h : step L (P, M) = (P, M))
    (w : List Bool) :
    let d := -L ^ 2 * P * M
    let G := evalTurnWord (centeredTurns L P M) w
    G 0 = 0 ∧ deriv G 0 = d ^ w.length ∧
      deriv (deriv G) 0 =
        d ^ w.length * wordCurvature d (centeredTurnCurvature L P M) w := by
  obtain ⟨hValue, _, h₁, h₂⟩ := evalTurnWord_derivatives
    (fun t ↦ (centeredTurn_derivative_data h t).1)
    (fun t ↦ (centeredTurn_derivative_data h t).2.1)
    (fun t ↦ (centeredTurn_derivative_data h t).2.2.1)
    (fun t ↦ (centeredTurn_derivative_data h t).2.2.2) w
  exact ⟨hValue, h₁.deriv, h₂.deriv⟩

theorem centeredTurnWord_second_ratio {L P M : ℂ} (h : step L (P, M) = (P, M))
    (hd : -L ^ 2 * P * M ≠ 0) (w : List Bool) :
    let G := evalTurnWord (centeredTurns L P M) w
    deriv (deriv G) 0 / deriv G 0 =
      wordCurvature (-L ^ 2 * P * M) (centeredTurnCurvature L P M) w := by
  dsimp only
  obtain ⟨_, h₁, h₂⟩ := centeredTurnWord_derivatives h w
  rw [h₁, h₂, mul_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ hd)]

theorem dottieTurnWord_gap {L P M : ℂ} (h : step L (P, M) = (P, M))
    (hd : -L ^ 2 * P * M ≠ 0) (r : ℕ) :
    let d := -L ^ 2 * P * M
    let W := turnWordPair (fun _ ↦ []) r
    let A := evalTurnWord (centeredTurns L P M) W.1
    let B := evalTurnWord (centeredTurns L P M) W.2
    deriv (deriv A) 0 / deriv A 0 - deriv (deriv B) 0 / deriv B 0 =
      (-2 * L + L ^ 2 * (P - M)) * ∏ k ∈ range r, (1 - d ^ (2 ^ k)) := by
  dsimp only
  rw [centeredTurnWord_second_ratio h hd, centeredTurnWord_second_ratio h hd]
  change turnWordGap (-L ^ 2 * P * M) (centeredTurnCurvature L P M) (fun _ ↦ []) r = _
  rw [turnWordGap_empty]
  congr 1
  simp only [centeredTurnCurvature]
  ring

/-- A pair of seven-turn words gives three factors of 1 - d.
Both words use four copies of the first turn and three of the second. -/
theorem wordCurvature_seven_turn_example {R : Type*} [CommRing R] (d : R) (c : Bool → R) :
    wordCurvature d c [true, false, false, true, true, true, false] -
      wordCurvature d c [false, true, true, true, false, false, true] =
      (c true - c false) * (1 - d) * (1 - d ^ 2) * (1 - d ^ 3) := by
  simp only [wordCurvature, mul_zero, add_zero]
  ring

#print axioms centeredTurnWord_derivatives
#print axioms dottieTurnWord_gap
#print axioms wordCurvature_seven_turn_example

end SuperZeta.Reciprocal
