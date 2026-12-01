import LiuFrobeniusReturn
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators

/-! The right-hand conjugation comes from the rational swap of the
cubic phase coordinates. Both prime-weight sums are preserved on
the fibers that enter Liu's comparison. -/

namespace SuperZetaResearch.LiuComparison

open Finset

variable {J G A : Type*} [Group J] [Group G] [CommGroup A]

/-- The sum of the distinguished derivatives has the same partners
when the source embeddings lie in the identity fiber. -/
theorem right_mark_distinguished_sum (π : J →* G) (ab : J →* A)
    (hjoint : Function.Injective (fun x : J ↦ (π x, ab x)))
    (s : Finset J) (c g : J) (j : ℕ) (κ : J → ℝ) (a : ℝ)
    (h : ∀ τ ∈ s, π τ = 1) :
    (∑ τ ∈ s, max 0 (a - κ (g ^ j * τ * c))) =
      ∑ τ ∈ s, max 0 (a - κ (g ^ j * c * τ)) := by
  apply sum_congr rfl
  intro τ hτ
  rw [same_step_on_weight_fibers π ab hjoint (Or.inl (h τ hτ)) j]

/-- Only the high-weight fiber contributes positive weight drops.
The right-hand mark gives exactly the same drop sum. -/
theorem right_mark_weight_drop_sum (π : J →* G) (ab : J →* A)
    (hjoint : Function.Injective (fun x : J ↦ (π x, ab x)))
    (s : Finset J) (c g : J) (j : ℕ) (κ : J → ℝ) {κ₀ q : ℝ}
    (hκ₀ : 0 ≤ κ₀) (hq : 1 ≤ q) (hLower : ∀ τ, κ₀ ≤ κ τ)
    (hHigh : ∀ τ ∈ s, κ τ ≠ κ₀ → π τ = π c) :
    (∑ τ ∈ s, max 0 (κ τ / q - κ (g ^ j * τ * c))) =
      ∑ τ ∈ s, max 0 (κ τ / q - κ (g ^ j * c * τ)) := by
  apply sum_congr rfl
  intro τ hτ
  by_cases h : κ τ = κ₀
  · have hLow : κ₀ / q ≤ κ₀ := div_le_self hκ₀ hq
    rw [h, max_eq_left (sub_nonpos.mpr (hLow.trans (hLower _))),
      max_eq_left (sub_nonpos.mpr (hLow.trans (hLower _)))]
  · rw [same_step_on_weight_fibers π ab hjoint (Or.inr (hHigh τ hτ h)) j]

theorem right_mark_twice {c g τ : J} (hc : c * c = 1) (e : ℕ) :
    g ^ e * (g ^ e * τ * c) * c = g ^ (2 * e) * τ := by
  calc
    _ = (g ^ e * g ^ e) * τ * (c * c) := by simp only [mul_assoc]
    _ = _ := by rw [hc, mul_one, ← pow_add, two_mul]

/-- Two conjugate steps return to the same weighted fiber exactly at
the ordinary Frobenius return of depth twice the original depth. -/
theorem right_mark_twice_same_fiber (π : J →* G) {c g τ : J} (hc : c * c = 1) (e : ℕ) :
    π (g ^ e * (g ^ e * τ * c) * c) = π τ ↔ (π g) ^ (2 * e) = 1 := by
  rw [right_mark_twice hc, map_mul, map_pow]
  constructor
  · intro h
    exact mul_right_cancel (h.trans (one_mul _).symm)
  · intro h
    rw [h, one_mul]

private theorem doubled_right_mark_iterate (g c τ : J) (b : Bool) (e : ℕ) :
    ((fun t : J × Bool ↦ (g * t.1 * c, !t.2))^[e]) (τ, b) =
      (g ^ e * τ * c ^ e, (Bool.not^[e]) b) := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply',
      pow_succ' g, pow_succ c]
    simp only [mul_assoc]

/-- At odd inert depths the partner applies the conjugation mark and
exchanges the forward and reverse lists. -/
theorem doubled_right_mark_odd (g c τ : J) (b : Bool) (k : ℕ) (hc : c * c = 1) :
    ((fun t : J × Bool ↦ (g * t.1 * c, !t.2))^[2 * k + 1]) (τ, b) =
      (g ^ (2 * k + 1) * τ * c, !b) := by
  have hcOdd : c ^ (2 * k + 1) = c := by
    rw [pow_succ, pow_mul, pow_two, hc, one_pow, one_mul]
  have hb : Bool.not^[2] = id := by
    funext b
    cases b <;> rfl
  rw [doubled_right_mark_iterate, hcOdd, Function.iterate_succ_apply',
    Function.iterate_mul, hb, Function.iterate_id]
  rfl

/-- A count using the same weight on either copy doubles exactly,
including the per-partner terms of the derivative deduction. -/
theorem doubled_theta_weight_sum {T : Type*} [Fintype T]
    (s : T → T) (weight : T → T → ℝ) :
    (∑ a : T × Bool, weight a.1 (s a.1)) = 2 * ∑ t, weight t (s t) := by
  simp [Fintype.sum_prod_type, sum_add_distrib, two_mul]

#print axioms right_mark_distinguished_sum
#print axioms right_mark_weight_drop_sum
#print axioms right_mark_twice
#print axioms right_mark_twice_same_fiber
#print axioms doubled_right_mark_odd
#print axioms doubled_theta_weight_sum

end SuperZetaResearch.LiuComparison
