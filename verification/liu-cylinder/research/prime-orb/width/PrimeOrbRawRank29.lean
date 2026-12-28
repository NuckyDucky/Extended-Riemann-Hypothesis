import PrimeOrbRawWitness29
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Both adjacent cuts of a single exact crossing

The two cuts follow the arrangement in CylinderRectangle and CylinderShop.
Here the factors are integer matrices. Neither the sizes of the entries
nor any external capacity constraint are assumed.
-/

namespace PrimeOrb.RawWitness
variable {k m : ℕ}

/-- An identity on pairs of k-bit labels needs at least that many
intermediate labels in any factorization through pairs of m-bit labels. -/
private theorem factor_width (L : Pair k → Pair m → ℤ) (R : Pair m → Pair k → ℤ)
    (h : ∀ p q, (∑ s, L p s * R s q) = if p = q then 1 else 0) : k ≤ m := by
  have prod : Matrix.of L * Matrix.of R = 1 := by
    ext p q
    simpa only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply] using h p q
  have c := (Matrix.rank_mul_le_left (Matrix.of L) (Matrix.of R)).trans
    (Matrix.rank_le_card_width (Matrix.of L))
  rw [prod, Matrix.rank_one] at c
  have card (n : ℕ) : Fintype.card (Pair n) = 2^(2*n) := by
    simp [Pair, Label, two_mul, pow_add]
  rw [card, card] at c
  have := (pow_le_pow_iff_right₀ (by decide : (1:ℕ) < 2)).mp c
  omega

/-- Keep (i,j) and (a,b) in their respective orders while exchanging the cuts. -/
private theorem swap_pairs {I J : Type} [Fintype I] [Fintype J]
    (f : I → I → J → J → ℤ) :
    (∑ i, ∑ j, ∑ a, ∑ b, f i j a b) = ∑ a, ∑ b, ∑ i, ∑ j, f i j a b := by
  have e : (∑ p : I × I, ∑ q : J × J, f p.1 p.2 q.1 q.2) =
      ∑ q : J × J, ∑ p : I × I, f p.1 p.2 q.1 q.2 := Finset.sum_comm
  simpa only [Fintype.sum_prod_type] using e

/-- Grouping sites (1,2) against (3,4) leaves the pair (a,b). -/
theorem exact_v (t : Raw k) (h : ∀ q, read t q = target q) : k ≤ t.v := by
  refine factor_width (k := k) (m := t.v)
    (fun p s => ∑ i, t.t₁ p.1 i s.2 * t.t₂ p.2 i s.1)
    (fun s q => ∑ j, t.t₃ q.1 j s.1 * t.t₄ q.2 j s.2) ?_
  rintro ⟨x,y⟩ ⟨z,w⟩
  have e : read t ((x,y),(z,w)) = if (x,y) = (z,w) then 1 else 0 := by
    rw [h]
    simp only [target, Prod.mk.injEq]
  rw [← e, read, swap_pairs, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm

/-- Grouping sites (1,4) against (3,2) leaves the pair (i,j). -/
theorem exact_u (t : Raw k) (h : ∀ q, read t q = target q) : k ≤ t.u := by
  refine factor_width (k := k) (m := t.u)
    (fun p s => ∑ b, t.t₁ p.1 s.1 b * t.t₄ p.2 s.2 b)
    (fun s q => ∑ a, t.t₃ q.1 s.2 a * t.t₂ q.2 s.1 a) ?_
  rintro ⟨x,w⟩ ⟨z,y⟩
  have e : read t ((x,y),(z,w)) = if (x,w) = (z,y) then 1 else 0 := by
    rw [h]
    simp only [target, Prod.mk.injEq, eq_comm (a := y) (b := w)]
  rw [← e, read, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun b _ => by ac_rfl

theorem exact_widths (t : Raw k) (h : ∀ q, read t q = target q) :
    k ≤ t.u ∧ k ≤ t.v :=
  ⟨exact_u t h, exact_v t h⟩

theorem exact_oversized (t : Raw k) (h : ∀ q, read t q = target q) (hk : 0 < k) :
    k < t.u + t.v := by
  obtain ⟨hu,hv⟩ := exact_widths t h
  omega

end PrimeOrb.RawWitness

#print axioms PrimeOrb.RawWitness.exact_v
#print axioms PrimeOrb.RawWitness.exact_u
#print axioms PrimeOrb.RawWitness.exact_widths
#print axioms PrimeOrb.RawWitness.exact_oversized
