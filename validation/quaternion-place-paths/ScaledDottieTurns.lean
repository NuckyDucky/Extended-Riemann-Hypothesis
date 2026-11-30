import DottieReturnWordCancellation
import Mathlib.Data.Nat.Choose.Sum

/-! Rescale the displacement inside one centered return. This lets a turn
carry an integer weight while all of the returns keep the same multiplier. -/

noncomputable section

namespace SuperZeta.Reciprocal

open Finset
open scoped BigOperators

def scaledTurn (F : ℂ → ℂ) (a z : ℂ) : ℂ := F (a * z) / a

private theorem scaledTurn_hasDerivAt {F : ℂ → ℂ} {a : ℂ} (ha : a ≠ 0)
    (hF : Differentiable ℂ F) (z : ℂ) :
    HasDerivAt (scaledTurn F a) (deriv F (a * z)) z := by
  have h := (((hF (a * z)).hasDerivAt.comp z ((hasDerivAt_id z).const_mul a))).div_const a
  change HasDerivAt (fun w : ℂ ↦ F (a * w) / a) ((deriv F (a * z) * (a * 1)) / a) z at h
  rw [mul_one, mul_div_cancel_right₀ _ ha] at h
  exact h

theorem scaledTurn_derivatives {F : ℂ → ℂ} {a d c : ℂ} (ha : a ≠ 0)
    (hF : Differentiable ℂ F) (hfix : F 0 = 0) (hFirst : deriv F 0 = d)
    (hSecond : HasDerivAt (deriv F) (d * c) 0) :
    scaledTurn F a 0 = 0 ∧
      deriv (scaledTurn F a) 0 = d ∧
      HasDerivAt (deriv (scaledTurn F a)) (d * (a * c)) 0 := by
  have hDeriv : deriv (scaledTurn F a) = (fun z ↦ deriv F (a * z)) :=
    funext fun z ↦ (scaledTurn_hasDerivAt ha hF z).deriv
  refine ⟨by simp [scaledTurn, hfix], ?_, ?_⟩
  · simpa only [hDeriv, mul_zero] using hFirst
  · rw [hDeriv]
    have hh : HasDerivAt (deriv F) (d * c) (a * 0) := by simpa only [mul_zero] using hSecond
    have hComp := hh.comp 0 ((hasDerivAt_id (0 : ℂ)).const_mul a)
    change HasDerivAt (fun w : ℂ ↦ deriv F (a * w)) (d * c * (a * 1)) 0 at hComp
    convert hComp using 1
    ring

/-- Give equal position weights to both words. Exchange the orders at every
other marked position, where the weight is the binomial coefficient. -/
theorem binomial_turn_gap {R : Type*} [CommRing R] (d : R) (stride r : ℕ) :
    (∑ k ∈ range (r + 1), (-1 : R) ^ k * (r.choose k : R) * d ^ (stride * k)) =
      (1 - d ^ stride) ^ r := by
  rw [show (1 - d ^ stride) = (-1 : R) * d ^ stride + 1 by ring, add_pow]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_pow, one_pow, mul_one, pow_mul]
  ring

/-- A label identifies a turn and its displacement scale. Use scale one for
an unweighted turn, including the common filler between marked positions. -/
def turnWeight (t : Bool × ℕ) : ℕ := max 1 t.2

def weightedTurnCurvature {R : Type*} [Semiring R] (c : Bool → R) (t : Bool × ℕ) : R :=
  (turnWeight t : R) * c t.1

private def binomialTurnLabel (r k : ℕ) (left : Bool) : Bool × ℕ :=
  (if Even k then left else !left, r.choose k)

private def binomialTurnBlocks (spacer r : ℕ) (left : Bool) : ℕ → List (Bool × ℕ)
  | 0 => []
  | k + 1 => binomialTurnBlocks spacer r left k ++
    (binomialTurnLabel r k left :: List.replicate spacer (true, 1))

/-- The marked positions are 0, spacer+1, ..., (spacer+1)*r.
The two words use identical scales and filler. -/
def binomialTurnWord (spacer r : ℕ) (left : Bool) : List (Bool × ℕ) :=
  binomialTurnBlocks spacer r left r ++ [binomialTurnLabel r r left]

private theorem binomialTurnBlocks_length (spacer r : ℕ) (left : Bool) (n : ℕ) :
    (binomialTurnBlocks spacer r left n).length = (spacer + 1) * n := by
  induction n with
  | zero => simp [binomialTurnBlocks]
  | succ n ih =>
    simp only [binomialTurnBlocks, List.length_append, List.length_cons, List.length_replicate, ih]
    ring

theorem binomialTurnWord_length (spacer r : ℕ) (left : Bool) :
    (binomialTurnWord spacer r left).length = (spacer + 1) * r + 1 := by
  simp [binomialTurnWord, binomialTurnBlocks_length]

private theorem binomialTurnLabel_gap {R : Type*} [CommRing R] (c : Bool → R)
    {r k : ℕ} (hk : k ≤ r) :
    weightedTurnCurvature c (binomialTurnLabel r k true) -
      weightedTurnCurvature c (binomialTurnLabel r k false) =
      (-1 : R) ^ k * (r.choose k : R) * (c true - c false) := by
  have hScale : max 1 (r.choose k) = r.choose k := max_eq_right (Nat.choose_pos hk)
  by_cases h : Even k <;>
    simp [weightedTurnCurvature, binomialTurnLabel, turnWeight, hScale, neg_one_pow_eq_ite, h] <;> ring

private theorem binomialTurnBlocks_gap {R : Type*} [CommRing R] (d : R) (c : Bool → R)
    (spacer r n : ℕ) (hn : n ≤ r) :
    wordCurvature d (weightedTurnCurvature c) (binomialTurnBlocks spacer r true n) -
      wordCurvature d (weightedTurnCurvature c) (binomialTurnBlocks spacer r false n) =
      (c true - c false) * ∑ k ∈ range n,
        (-1 : R) ^ k * (r.choose k : R) * d ^ ((spacer + 1) * k) := by
  induction n with
  | zero => simp [binomialTurnBlocks, wordCurvature]
  | succ n ih =>
    have hTail := binomialTurnLabel_gap c (Nat.le_of_succ_le hn)
    simp only [binomialTurnBlocks, wordCurvature_append, binomialTurnBlocks_length,
      wordCurvature, sum_range_succ]
    linear_combination ih (Nat.le_of_succ_le hn) + d ^ ((spacer + 1) * n) * hTail

theorem binomialTurnWord_curvature_gap {R : Type*} [CommRing R] (d : R) (c : Bool → R)
    (spacer r : ℕ) :
    wordCurvature d (weightedTurnCurvature c) (binomialTurnWord spacer r true) -
      wordCurvature d (weightedTurnCurvature c) (binomialTurnWord spacer r false) =
      (c true - c false) * (1 - d ^ (spacer + 1)) ^ r := by
  rw [← binomial_turn_gap d (spacer + 1) r, sum_range_succ]
  simp only [binomialTurnWord, wordCurvature_append, binomialTurnBlocks_length,
    wordCurvature, mul_zero, add_zero]
  linear_combination binomialTurnBlocks_gap d c spacer r r (le_refl _) +
    d ^ ((spacer + 1) * r) * binomialTurnLabel_gap c (le_refl r)

def weightedCenteredTurn (L P M : ℂ) (t : Bool × ℕ) : ℂ → ℂ :=
  scaledTurn (centeredTurns L P M t.1) (turnWeight t)

theorem weightedCenteredTurnWord_second_ratio {L P M : ℂ} (h : step L (P, M) = (P, M))
    (hd : -L ^ 2 * P * M ≠ 0) (w : List (Bool × ℕ)) :
    let G := evalTurnWord (weightedCenteredTurn L P M) w
    deriv (deriv G) 0 / deriv G 0 =
      wordCurvature (-L ^ 2 * P * M) (weightedTurnCurvature (centeredTurnCurvature L P M)) w := by
  dsimp only
  have ha (t : Bool × ℕ) : (turnWeight t : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by unfold turnWeight; omega)
  have hDiff (t : Bool × ℕ) : Differentiable ℂ (weightedCenteredTurn L P M t) := fun z ↦
    (scaledTurn_hasDerivAt (ha t) (centeredTurn_derivative_data h t.1).1 z).differentiableAt
  have hScale (t : Bool × ℕ) := scaledTurn_derivatives (ha t)
    (centeredTurn_derivative_data h t.1).1 (centeredTurn_derivative_data h t.1).2.1
    (centeredTurn_derivative_data h t.1).2.2.1.deriv (centeredTurn_derivative_data h t.1).2.2.2
  have hFirst (t : Bool × ℕ) : HasDerivAt (weightedCenteredTurn L P M t) (-L ^ 2 * P * M) 0 := by
    have hAt := ((hDiff t) 0).hasDerivAt
    change HasDerivAt (scaledTurn (centeredTurns L P M t.1) (turnWeight t))
      (deriv (scaledTurn (centeredTurns L P M t.1) (turnWeight t)) 0) 0 at hAt
    rw [(hScale t).2.1] at hAt
    exact hAt
  obtain ⟨_, _, h₁, h₂⟩ := evalTurnWord_derivatives hDiff (fun t ↦ (hScale t).1) hFirst
    (c := weightedTurnCurvature (centeredTurnCurvature L P M)) (fun t ↦ (hScale t).2.2) w
  rw [h₁.deriv, h₂.deriv, mul_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ hd)]

/-- The factor at every weighted layer is the same, and the word length
is only linear in the number of layers. -/
theorem binomialDottieTurnWord_gap {L P M : ℂ} (h : step L (P, M) = (P, M))
    (hd : -L ^ 2 * P * M ≠ 0) (spacer r : ℕ) :
    let d := -L ^ 2 * P * M
    let A := evalTurnWord (weightedCenteredTurn L P M) (binomialTurnWord spacer r true)
    let B := evalTurnWord (weightedCenteredTurn L P M) (binomialTurnWord spacer r false)
    deriv (deriv A) 0 / deriv A 0 - deriv (deriv B) 0 / deriv B 0 =
      (-2 * L + L ^ 2 * (P - M)) * (1 - d ^ (spacer + 1)) ^ r := by
  dsimp only
  rw [weightedCenteredTurnWord_second_ratio h hd, weightedCenteredTurnWord_second_ratio h hd,
    binomialTurnWord_curvature_gap]
  congr 1
  simp only [centeredTurnCurvature]
  ring

#print axioms scaledTurn_derivatives
#print axioms binomial_turn_gap
#print axioms binomialTurnWord_length
#print axioms binomialTurnWord_curvature_gap
#print axioms binomialDottieTurnWord_gap

end SuperZeta.Reciprocal
