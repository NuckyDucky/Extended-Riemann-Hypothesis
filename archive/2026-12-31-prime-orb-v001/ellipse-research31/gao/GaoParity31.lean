import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Ring

/-! Purely finite identities for the discriminant −23 table.
A rational prime tagged ramified is always treated as small. No quotient
or inverse in the coefficient ring is needed. -/

namespace GaoParity31

inductive Kind where
  | principal | turn | inert | ramified
  deriving DecidableEq

variable {R : Type*} [CommRing R] {ι : Type*}

def inv (k : Kind) (t : R) : R :=
  match k with
  | .principal => (1-t)^2
  | .turn => 1+t+t^2
  | .inert => 1-t^2
  | .ramified => 1-t

def sq (k : Kind) (t : R) : R :=
  match k with
  | .principal => (1+t)^2
  | .turn => 1-t+t^2
  | .inert => 1+t^2
  | .ramified => 1+t

def eps (k : Kind) : R :=
  match k with
  | .principal | .turn => 1
  | .inert => -1
  | .ramified => 0

/-- Every squarefree ideal factor satisfies q(t)b(t)=b(t²). -/
theorem square_local (k : Kind) (t : R) : sq k t * inv k t = inv k (t^2) := by
  cases k <;> simp only [sq, inv] <;> ring

theorem square_product (P : Finset ι) (k : ι → Kind) (t : ι → R) :
    (∏ p ∈ P, sq (k p) (t p)) * (∏ p ∈ P, inv (k p) (t p)) =
      ∏ p ∈ P, inv (k p) ((t p)^2) := by
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun p _ => square_local _ _

def flip (small : Prop) [Decidable small] (k : Kind) (t : R) : R :=
  if small then inv k t else inv k (-t)

/-- Clearing denominators gives the small-prime b/q and the large-prime
(1-t²)/(1-εt²), which equals one on the split classes. -/
def num (small : Prop) [Decidable small] (k : Kind) (t : R) : R :=
  if small then inv k t else 1-t^2

def den (small : Prop) [Decidable small] (k : Kind) (t : R) : R :=
  if small then sq k t else 1-eps k*t^2

theorem flip_local (s : Prop) [Decidable s] (k : Kind) (t : R)
    (ram : k = .ramified → s) :
    flip s k t * den s k t = sq k t * num s k t := by
  by_cases h : s
  · simp only [flip, num, den, if_pos h, mul_comm]
  · cases k with
    | ramified => exact (h (ram rfl)).elim
    | _ => simp only [flip, num, den, if_neg h, inv, sq, eps] <;> ring

theorem flip_product (P : Finset ι) (s : ι → Prop) [DecidablePred s]
    (k : ι → Kind) (t : ι → R) (ram : ∀ p ∈ P, k p = .ramified → s p) :
    (∏ p ∈ P, flip (s p) (k p) (t p)) * (∏ p ∈ P, den (s p) (k p) (t p)) =
    (∏ p ∈ P, sq (k p) (t p)) * (∏ p ∈ P, num (s p) (k p) (t p)) := by
  simp only [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun p hp => flip_local _ _ _ (ram p hp)

/-- Weighted parity of an arbitrary finite set of squarefree ideals,
including a separate summand for zero prime factors. -/
theorem ideal_even (P : Finset ι) (n : ι → ℕ) (w : ι → R) :
    (∑ i ∈ P, w i) + (∑ i ∈ P, (-1 : R)^(n i) * w i) =
      2 * (∑ i ∈ P with Even (n i) ∧ 0 < n i, w i) +
      2 * (∑ i ∈ P with n i = 0, w i) := by
  simp only [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : n i = 0
  · simp [h, two_mul]
  · have h' := Nat.pos_of_ne_zero h
    rw [neg_one_pow_eq_ite]
    by_cases he : Even (n i) <;> simp [he, h, h', two_mul]

/-- At an inert prime, coefficients after the constant in
(1-t²)/(1+t²) are 2(-1)^j at t^(2j). -/
def inertCoeff (j : ℕ) : R := if j = 0 then 1 else 2 * (-1 : R)^j

theorem inert_recurrence (j : ℕ) :
    (inertCoeff (j+1) : R) + inertCoeff j = if j = 0 then -1 else 0 := by
  cases j with
  | zero => simp [inertCoeff] <;> ring
  | succ j => simp only [inertCoeff, Nat.succ_ne_zero, if_false, pow_succ] <;> ring

end GaoParity31

#print axioms GaoParity31.square_local
#print axioms GaoParity31.square_product
#print axioms GaoParity31.flip_local
#print axioms GaoParity31.flip_product
#print axioms GaoParity31.ideal_even
#print axioms GaoParity31.inert_recurrence

