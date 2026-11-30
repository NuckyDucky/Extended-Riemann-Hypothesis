import SuperZeta.Reciprocal
import Mathlib.Algebra.Ring.GeomSum

/-! Compare two chronological lists of turns at a common centered multiplier.
The two lists are built by concatenating the shorter words in opposite orders. -/

namespace SuperZeta.Reciprocal

open Finset
open scoped BigOperators

/-- Normalized second derivative of a word whose turns all have multiplier d. -/
def wordCurvature {R α : Type*} [Semiring R] (d : R) (c : α → R) : List α → R
  | [] => 0
  | t :: w => c t + d * wordCurvature d c w

theorem wordCurvature_append {R α : Type*} [Semiring R] (d : R) (c : α → R)
    (a b : List α) :
    wordCurvature d c (a ++ b) = wordCurvature d c a + d ^ a.length * wordCurvature d c b := by
  induction a with
  | nil => simp [wordCurvature]
  | cons t a ih =>
    rw [List.cons_append, wordCurvature, ih, wordCurvature, List.length_cons, pow_succ']
    simp only [mul_add, mul_assoc, add_assoc]

/-- An identical spacer can be inserted between the two orders at each depth. -/
def turnWordPair (spacer : ℕ → List Bool) : ℕ → List Bool × List Bool
  | 0 => ([true], [false])
  | r + 1 =>
    let (a, b) := turnWordPair spacer r
    (a ++ spacer r ++ b, b ++ spacer r ++ a)

theorem turnWordPair_length_eq (spacer : ℕ → List Bool) (r : ℕ) :
    (turnWordPair spacer r).1.length = (turnWordPair spacer r).2.length := by
  cases r with
  | zero => rfl
  | succ r => simp [turnWordPair, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem turnWordPair_count_eq (spacer : ℕ → List Bool) (r : ℕ) (t : Bool) :
    (turnWordPair spacer (r + 1)).1.count t = (turnWordPair spacer (r + 1)).2.count t := by
  simp [turnWordPair, List.count_append, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem turnWordPair_length_empty (r : ℕ) :
    (turnWordPair (fun _ ↦ []) r).1.length = 2 ^ r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [turnWordPair, List.length_append, List.length_nil, add_zero,
      ← turnWordPair_length_eq (fun _ ↦ []) r, ih, pow_succ]
    omega

theorem turnWordPair_length_add_spacer (s : List Bool) (r : ℕ) :
    (turnWordPair (fun _ ↦ s) r).1.length + s.length = (s.length + 1) * 2 ^ r := by
  induction r with
  | zero => simp [turnWordPair, Nat.add_comm]
  | succ r ih =>
    simp only [turnWordPair, List.length_append, ← turnWordPair_length_eq (fun _ ↦ s) r]
    calc
      _ = 2 * ((turnWordPair (fun _ ↦ s) r).1.length + s.length) := by ring
      _ = _ := by rw [ih, pow_succ]; ring

def turnWordGap {R : Type*} [Ring R]
    (d : R) (c : Bool → R) (spacer : ℕ → List Bool) (r : ℕ) : R :=
  wordCurvature d c (turnWordPair spacer r).1 - wordCurvature d c (turnWordPair spacer r).2

theorem turnWordGap_succ {R : Type*} [CommRing R] (d : R) (c : Bool → R)
    (spacer : ℕ → List Bool) (r : ℕ) :
    turnWordGap d c spacer (r + 1) =
      (1 - d ^ ((turnWordPair spacer r).1.length + (spacer r).length)) *
        turnWordGap d c spacer r := by
  simp only [turnWordGap, turnWordPair, wordCurvature_append, List.length_append, pow_add,
    ← turnWordPair_length_eq spacer r]
  ring

theorem turnWordGap_product {R : Type*} [CommRing R] (d : R) (c : Bool → R)
    (spacer : ℕ → List Bool) (r : ℕ) :
    turnWordGap d c spacer r =
      (c true - c false) * ∏ k ∈ range r, (1 - d ^ ((turnWordPair spacer k).1.length +
        (spacer k).length)) := by
  induction r with
  | zero => simp [turnWordGap, turnWordPair, wordCurvature]
  | succ r ih => rw [turnWordGap_succ, ih, prod_range_succ]; ring

theorem turnWordGap_empty {R : Type*} [CommRing R] (d : R) (c : Bool → R) (r : ℕ) :
    turnWordGap d c (fun _ ↦ []) r =
      (c true - c false) * ∏ k ∈ range r, (1 - d ^ (2 ^ k)) := by
  simp only [turnWordGap_product, turnWordPair_length_empty, List.length_nil, add_zero]

/-- Each swap supplies one factor of 1 - d, even with an identical spacer. -/
theorem turnWordGap_factor {R : Type*} [CommRing R] (d : R) (c : Bool → R)
    (spacer : ℕ → List Bool) (r : ℕ) :
    turnWordGap d c spacer r = (1 - d) ^ r *
      ((c true - c false) *
        ∏ k ∈ range r, ∑ j ∈ range ((turnWordPair spacer k).1.length + (spacer k).length), d ^ j) := by
  rw [turnWordGap_product]
  simp_rw [← geom_sum_mul_neg d]
  rw [prod_mul_distrib, prod_const, card_range]
  ring

/-- A common local divisibility at each depth multiplies across the ordered word. -/
theorem dvd_turnWordGap_of_local_dvd {R : Type*} [CommRing R] (d m : R) (c : Bool → R)
    (spacer : ℕ → List Bool) (r : ℕ)
    (h : ∀ k < r, m ∣ 1 - d ^ ((turnWordPair spacer k).1.length + (spacer k).length)) :
    m ^ r ∣ turnWordGap d c spacer r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [turnWordGap_succ, pow_succ' m r]
    exact mul_dvd_mul (h r (Nat.lt_succ_self r))
      (ih (fun k hk ↦ h k (hk.trans (Nat.lt_succ_self r))))

theorem dvd_turnWordGap_of_constant_spacer {R : Type*} [CommRing R] (d m : R)
    (c : Bool → R) (s : List Bool) (r : ℕ) (h : m ∣ 1 - d ^ (s.length + 1)) :
    m ^ r ∣ turnWordGap d c (fun _ ↦ s) r := by
  apply dvd_turnWordGap_of_local_dvd
  intro k _
  rw [turnWordPair_length_add_spacer, pow_mul]
  exact h.trans (by simpa only [one_pow] using
    sub_dvd_pow_sub_pow (1 : R) (d ^ (s.length + 1)) (2 ^ k))

theorem map_turnWordGap {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (d : R) (c : Bool → R) (spacer : ℕ → List Bool) (r : ℕ) :
    f (turnWordGap d c spacer r) = turnWordGap (f d) (fun t ↦ f (c t)) spacer r := by
  simp only [turnWordGap_product, map_mul, map_sub, map_prod, map_one, map_pow]

noncomputable section

/-- Turn labels are read from first to last. -/
def evalTurnWord {α : Type*} (F : α → ℂ → ℂ) : List α → ℂ → ℂ
  | [] => id
  | t :: w => evalTurnWord F w ∘ F t

theorem evalTurnWord_derivatives {α : Type*} {F : α → ℂ → ℂ} {d : ℂ} {c : α → ℂ}
    (hF : ∀ t, Differentiable ℂ (F t))
    (hfix : ∀ t, F t 0 = 0)
    (hfirst : ∀ t, HasDerivAt (F t) d 0)
    (hsecond : ∀ t, HasDerivAt (deriv (F t)) (d * c t) 0)
    (w : List α) :
    evalTurnWord F w 0 = 0 ∧ Differentiable ℂ (evalTurnWord F w) ∧
      HasDerivAt (evalTurnWord F w) (d ^ w.length) 0 ∧
      HasDerivAt (deriv (evalTurnWord F w)) (d ^ w.length * wordCurvature d c w) 0 := by
  induction w with
  | nil =>
    simp only [evalTurnWord, List.length_nil, pow_zero, wordCurvature, mul_zero]
    refine ⟨rfl, differentiable_id, hasDerivAt_id _, ?_⟩
    rw [show deriv (id : ℂ → ℂ) = (fun _ ↦ 1) from funext fun z ↦ (hasDerivAt_id z).deriv]
    exact hasDerivAt_const 0 _
  | cons t w ih =>
    obtain ⟨hzero, hdiff, h₁, h₂⟩ := ih
    let G := evalTurnWord F w
    have h₁' : HasDerivAt G (d ^ w.length) (F t 0) := by rw [hfix t]; exact h₁
    have h₂' : HasDerivAt (deriv G) (d ^ w.length * wordCurvature d c w) (F t 0) := by
      rw [hfix t]; exact h₂
    have hder : deriv (G ∘ F t) = fun z ↦ deriv G (F t z) * deriv (F t) z :=
      funext fun z ↦ (((hdiff (F t z)).hasDerivAt).comp z ((hF t z).hasDerivAt)).deriv
    refine ⟨by simpa only [evalTurnWord, Function.comp_apply, hfix] using hzero,
      hdiff.comp (hF t), ?_, ?_⟩
    · simpa only [evalTurnWord, List.length_cons, pow_succ] using h₁'.comp 0 (hfirst t)
    · change HasDerivAt (deriv (G ∘ F t))
        (d ^ (w.length + 1) * (c t + d * wordCurvature d c w)) 0
      rw [hder]
      have hProd : HasDerivAt (fun z ↦ deriv G (F t z) * deriv (F t) z)
          ((d ^ w.length * wordCurvature d c w * d) * d + d ^ w.length * (d * c t)) 0 := by
        simpa only [Function.comp_apply, h₁'.deriv, (hfirst t).deriv] using
          (h₂'.comp 0 (hfirst t)).fun_mul (hsecond t)
      convert hProd using 1
      rw [pow_succ]
      ring

#print axioms turnWordPair_count_eq
#print axioms turnWordGap_empty
#print axioms turnWordGap_factor
#print axioms dvd_turnWordGap_of_local_dvd
#print axioms dvd_turnWordGap_of_constant_spacer
#print axioms evalTurnWord_derivatives

end

end SuperZeta.Reciprocal
